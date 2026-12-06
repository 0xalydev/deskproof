#!/usr/bin/env node
// DeskProof differential test.
//
// Random sequences of trades, price moves, days, payout requests and holder-wallet readings are run
// through Mintdesk's real JS engine functions (engine.js, payouts.js, holderdesk.js, imported read-only
// from the Mintdesk folder) and, afterwards, through the compiled Lean model (deskproof-model).
// After every event both must report the same status, balance, floors, position, reserve and payout
// figures, in integer micro-USD.
//
// The engine runs isolated: a temporary database, no .env file loaded, no RPC or Phoenix connection
// (addresses point at 127.0.0.1:9), the clock mocked, and the payout sender mocked (no transfer is
// ever made). Nothing is written inside the Mintdesk folder.
//
// Usage: node diff/run.mjs [--seeds 600] [--steps 60] [--seed 1] [--strict] [--mintdesk DIR] [--model EXE]
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { pathToFileURL, fileURLToPath } from 'node:url';

const here = path.dirname(fileURLToPath(import.meta.url));
const root = path.resolve(here, '..');
const opt = {};
for (let i = 2; i < process.argv.length; i++) {
  const a = process.argv[i];
  if (a.startsWith('--')) opt[a.slice(2)] = process.argv[i + 1]?.startsWith('--') || process.argv[i + 1] === undefined ? true : process.argv[++i];
}
const SEEDS = Number(opt.seeds || process.env.SEEDS || 600);
const STEPS = Number(opt.steps || process.env.STEPS || 60);
const SEED0 = Number(opt.seed || process.env.SEED || 1);
const STRICT = !!opt.strict || process.env.STRICT === '1';
const MD = path.resolve(opt.mintdesk || process.env.MINTDESK_DIR || path.join(root, '..', 'mintdesk-solana'));
const EXE = path.resolve(opt.model || process.env.DESKPROOF_MODEL ||
  path.join(root, 'lean', '.lake', 'build', 'bin', process.platform === 'win32' ? 'deskproof-model.exe' : 'deskproof-model'));

if (!fs.existsSync(path.join(MD, 'src', 'engine', 'engine.js'))) {
  console.error(`Mintdesk engine not found at ${MD} (set MINTDESK_DIR or --mintdesk)`);
  process.exit(2);
}
if (!fs.existsSync(EXE)) { console.error(`Lean model executable not found at ${EXE} (run: cd lean && lake build)`); process.exit(2); }

// ---------- isolate the engine ----------
const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'deskproof-'));
for (const k of Object.keys(process.env)) {
  if (/KEY|SECRET|PRIVATE|TOKEN|^(TRADER_SPLIT|AUTO_PAYOUT|HOLDER_|PRICE_OVERRIDES|PROTOCOL_|INSURANCE_|FIRM_|PROTECTED_|CREDIT_|SOLANA_|PHOENIX_|POOL_|TREASURY_|TEAM_|DB_PATH|DOTENV_|JUPITER_|USDC_|NODE_ENV)/.test(k)) delete process.env[k];
}
Object.assign(process.env, {
  DOTENV_CONFIG_PATH: path.join(tmp, 'none.env'), // no such file: no .env is read
  DB_PATH: path.join(tmp, 'engine.db'),
  TOKEN_DATA_DIR: path.join(tmp, 'token'),
  SOLANA_RPC_URL: 'http://127.0.0.1:9',
  PHOENIX_API_URL: 'http://127.0.0.1:9',
  PHOENIX_WS_URL: 'ws://127.0.0.1:9',
  JUPITER_PRICE_URL: 'http://127.0.0.1:9',
  POOL_ADDRESS: '11111111111111111111111111111111',
  TOKEN_MINT: 'So11111111111111111111111111111111111111112', // switches holder desks on; the chain is never called
  HOLDER_FREE_DESK_MAX: '1000000000', // test sequences would otherwise fill the 100 open holder desks
  AUTO_PAYOUT_MAX_USDC: '1000000000', // no manual review: every payout goes straight to the (mocked) sender
});

const HOUR = 3600_000, DAY = 24 * HOUR;
const BASE = Date.UTC(2027, 0, 4, 0, 30);
let NOW = BASE;
Date.now = () => NOW;

const imp = (p) => import(pathToFileURL(path.join(MD, p)).href);
const { market } = await imp('src/market/phoenix.js');
market.watchBook = () => {}; market.unwatchBook = () => {};
const { engine } = await imp('src/engine/engine.js');
const { q } = await imp('src/db.js');
const payouts = await imp('src/services/payouts.js');
const holderdesk = await imp('src/services/holderdesk.js');
const { ensureUser } = await imp('src/services/auth.js');
const { PLANS, SIZES } = await imp('src/engine/plans.js');

// ---------- controlled market, holder wallets, reserve ----------
const COIN = 'DPX';
let MKT = null; // { mark, half, taker, fund, lev } in micro-USD / ppm
function setMarket() {
  const px = MKT.mark / 1e6;
  market.markets.set(COIN, {
    coin: COIN, dex: '', display: COIN, category: 'crypto', venue: 'phoenix', szDecimals: 0, hlMaxLev: 10, maxLev: 10, mmr: 1 / 80,
    fee: { maker: 0.0002, taker: MKT.taker / 1e6 }, mark: px, oracle: px, mid: px, funding: MKT.fund / 1e6, prevDayPx: px,
    dayVolume: 1e9, listed: true, ts: NOW,
  });
  market.books.set(COIN, { bids: [[(MKT.mark - MKT.half) / 1e6, 1e12]], asks: [[(MKT.mark + MKT.half) / 1e6, 1e12]], ts: NOW });
}
const HOLD = new Map(); // address -> whole tokens
let PRICE_CENTS = 1;
holderdesk._deps.fetchPrice = async () => PRICE_CENTS / 100;
holderdesk._deps.balance = async (a) => HOLD.get(a) ?? 0;
holderdesk._deps.balances = async (as) => new Map(as.map((a) => [a, HOLD.get(a) ?? 0]));

let POOL = 0; // reserve wallet, micro-USDC
let sent = 0;
const payDeps = {
  signer: () => true,
  usdcBalance: async () => POOL / 1e6,
  sendUsdc: async (_to, amount, onSig) => { const sig = `deskproof-sim-${++sent}`; onSig?.(sig, 1); POOL -= M(amount); return { hash: sig }; },
  txState: async () => 'pending',
  isHolder: async () => false,
};

const M = (x) => Math.round(x * 1e6);

// ---------- random ----------
function rng(seed) {
  let a = seed >>> 0;
  return () => { a = (a + 0x6D2B79F5) >>> 0; let t = a; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
}

// ---------- one sequence through the JS engine; the events are chosen as it runs ----------
const PLAN_KEY = { direct: 0, classic: 1, lean: 2, sprint: 3 };
const STATUS = { active: 0, breached: 1, passed: 2, closed: 3 };
const stats = { seqs: 0, events: 0, rejected: 0, breached: 0, passed: 0, closed: 0, payoutsPaid: 0, payoutsWaiting: 0, holder: 0, trades: 0, payoutRequests: 0, paused: 0, direct: 0, short: 0, firmShort: 0, shortExample: null };

async function runJs(idx, seed) {
  const r = rng(seed);
  const pick = (xs) => xs[Math.floor(r() * xs.length)];
  NOW = BASE + idx * 400 * DAY; // every sequence starts on a fresh day, far from the last one
  engine.clock();
  const address = `DeskProof${String(idx).padStart(6, '0')}`.padEnd(44, '1');
  ensureUser(address);
  MKT = { mark: (2000 + Math.floor(r() * 48000)) * 1e4, half: (1 + Math.floor(r() * 5)) * 1e4, taker: pick([100, 200, 500, 1000]), fund: pick([-300, -200, -100, 0, 100, 200, 300]), lev: pick([1, 2, 3, 5, 10]) };
  setMarket();
  POOL = pick([0, 50, 1000, 100000]) * 1e6;
  const mk = `${MKT.mark} ${MKT.half} ${MKT.taker} ${MKT.fund} ${MKT.lev}`;
  const lines = [];
  const out = [];
  let acc;
  const holder = r() < 0.25;
  if (holder) {
    stats.holder++;
    PRICE_CENTS = 1 + Math.floor(r() * 200);
    const usdWanted = pick([60, 120, 300]);
    HOLD.set(address, Math.ceil((usdWanted * 100) / PRICE_CENTS));
    lines.push(`holder 0 ${HOLD.get(address) * 1e6} ${HOLD.get(address) * PRICE_CENTS} ${POOL} ${mk}`);
    holderdesk._resetPrice();
    await holderdesk.claim({ address });
    acc = [...engine.active.values()].find((a) => a.address === address && a.holder_desk);
  } else {
    const plan = pick(['direct', 'classic', 'lean', 'sprint']);
    const size = pick(SIZES);
    const fee = M(PLANS[plan].prices[size]);
    lines.push(`seq ${PLAN_KEY[plan]} ${M(size)} ${fee} ${POOL} ${mk}`);
    acc = engine.createAccount({ address, plan, size, phase: PLANS[plan].startsAs, feePaid: PLANS[plan].prices[size] });
    POOL += fee;
  }
  engine.setLeverage(acc, COIN, MKT.lev, 'cross');
  const lineage = [acc.id];

  const render = (ok) => {
    const live = engine.get(acc.id);
    const row = q.get('SELECT payouts_count, paid_out FROM accounts WHERE id=?', acc.id);
    const a = live || acc;
    const f = engine.floors(a);
    const po = q.get('SELECT gross, trader_amount, firm_amount, reserved FROM payouts WHERE address=? ORDER BY created_at DESC, rowid DESC LIMIT 1', address);
    if (!(a.status in STATUS)) throw new Error(`unexpected status ${a.status}`);
    // Known finding: the engine's round6(claim * 0.8) can land one micro-dollar under the exact 80% (floating point).
    // Each payout's shortfall against the exact rule is measured from the engine's own numbers; outside --strict,
    // a shortfall of exactly $0.000001 is reported and added back before comparing. Anything else must match exactly.
    let lastShort = 0, paidShort = 0;
    for (const p of q.all('SELECT gross, trader_amount, status FROM payouts WHERE address=?', address)) {
      const short = Math.floor((M(p.gross) * 8) / 10) - M(p.trader_amount);
      if (short === 1) { if (p.status === 'paid') paidShort += 1; }
    }
    let lastFirmShort = 0;
    if (po) {
      const exact = Math.floor((M(po.gross) * 8) / 10);
      lastShort = exact - M(po.trader_amount) === 1 ? 1 : 0;
      lastFirmShort = M(po.gross) - exact - M(po.firm_amount) === 1 ? 1 : 0;
    }
    if (STRICT) lastShort = paidShort = lastFirmShort = 0;
    return [ok ? 1 : 0, STATUS[a.status], a.phase === 'eval' ? 0 : 1, lineage.indexOf(a.id), M(a.balance), M(a.day_open), M(a.day_flow),
      live ? (live.positions.get(COIN)?.szi || 0) : 0, Math.round(f.daily * 1e8), Math.round(f.total * 1e8), POOL - paidShort,
      live ? live.payouts_count : row.payouts_count, M(live ? live.paid_out : row.paid_out) + paidShort,
      po ? M(po.gross) : -1, po ? M(po.trader_amount) + lastShort : -1, po ? M(po.firm_amount) + lastFirmShort : -1, po ? M(po.reserved) : -1, a.hold_short ? 1 : 0].join(' ');
  };
  out.push(render(true));

  for (let i = 0; i < STEPS; i++) {
    const szi = engine.get(acc.id)?.positions.get(COIN)?.szi || 0;
    const markUsd = MKT.mark / 1e6;
    const maxUnits = Math.max(1, Math.floor((acc.initial * MKT.lev * 1.3) / markUsd));
    const x = r();
    let ev;
    if (acc.phase === 'funded' && !szi && r() < 0.12) ev = 'w'; // flat funded desk: ask for a payout now and then
    else if (x < 0.30) { // market order: open, add, close exactly, or flip (never a partial close)
      const k = 1 + Math.floor(r() * maxUnits * (szi ? 0.5 : 1));
      const dir = r() < 0.5 ? 1 : -1;
      if (!szi) ev = `t ${dir * k}`;
      else { const y = r(); ev = y < 0.4 ? `t ${Math.sign(szi) * k}` : y < 0.7 ? `t ${-szi}` : `t ${-szi - Math.sign(szi) * k}`; }
    } else if (x < 0.38) ev = 'c';
    else if (x < 0.68) { // price move, mostly small, often in the position's favour (so targets and payouts happen); stays at $20 or more
      const size = pick([0.002, 0.006, 0.015]);
      const g = szi && r() < 0.55 ? Math.sign(szi) * r() * size : (r() - 0.5) * 2 * size;
      ev = `p ${Math.max(2000, Math.round((MKT.mark / 1e4) * (1 + g))) * 1e4}`;
    } else if (x < 0.80) ev = 'd';
    else if (x < 0.92 || !holder) ev = szi && r() < 0.6 ? 'c' : 'w'; // a payout needs a flat desk: usually close first
    else { // holder wallet reading: price change, partial sell, buy, or sell everything
      const t0 = HOLD.get(address), y = r();
      const tokens = y < 0.4 ? t0 : y < 0.65 ? Math.floor(t0 * r()) : y < 0.9 ? t0 + Math.floor(r() * t0) : 0;
      const price = y < 0.4 ? Math.max(1, Math.round(PRICE_CENTS * (0.5 + r()))) : PRICE_CENTS;
      ev = `h ${tokens * 1e6} ${tokens * price}`;
      HOLD.set(address, tokens); PRICE_CENTS = price;
    }
    lines.push(ev);

    let ok = true;
    const [kind, a1] = ev.split(' ');
    try {
      if (kind === 't') { const qn = Number(a1); await engine.placeOrder(acc, { coin: COIN, side: qn > 0 ? 'B' : 'S', type: 'market', sz: Math.abs(qn) }); }
      else if (kind === 'c') await engine.closePosition(acc, COIN);
      else if (kind === 'p') { MKT.mark = Number(a1); setMarket(); }
      else if (kind === 'd') { NOW += DAY; setMarket(); engine.clock(); }
      else if (kind === 'w') payouts.requestPayout({ address }, acc.id, 'wallet');
      else if (kind === 'h') { holderdesk._resetPrice(); await holderdesk.watchJob(NOW); }
    } catch (e) {
      if (e?.status !== 400) throw e;
      ok = false; stats.rejected++;
    }
    await payouts.processPayouts(payDeps);
    if (acc.status === 'active') engine.tickAccount(acc);
    if (acc.status === 'passed') {
      stats.passed++;
      acc = engine.get(q.get('SELECT id FROM accounts WHERE parent_id=?', acc.id).id);
      lineage.push(acc.id);
      engine.setLeverage(acc, COIN, MKT.lev, 'cross');
    }
    out.push(render(ok));
    stats.events++;
    if (ok && kind === 't') stats.trades++;
    if (ok && kind === 'w') { stats.payoutRequests++; if (acc.plan === 'direct') stats.direct++; }
    if (acc.hold_short) stats.paused++;
  }
  if (acc.status === 'breached') stats.breached++;
  if (acc.status === 'closed') stats.closed++;
  stats.payoutsPaid += q.get("SELECT COUNT(*) n FROM payouts WHERE address=? AND status='paid'", address).n;
  for (const p of q.all('SELECT gross, trader_amount, firm_amount FROM payouts WHERE address=?', address)) {
    const exact = Math.floor((M(p.gross) * 8) / 10);
    const ts = exact - M(p.trader_amount) === 1, fsh = M(p.gross) - exact - M(p.firm_amount) === 1;
    if (ts) stats.short++;
    if (fsh) stats.firmShort++;
    if ((ts || fsh) && !stats.shortExample) stats.shortExample = `seed ${seed}: gross ${M(p.gross)}, engine trader ${M(p.trader_amount)} + firm ${M(p.firm_amount)} = ${M(p.trader_amount) + M(p.firm_amount)}; exact: trader ${exact} + firm ${M(p.gross) - exact} (micro-USD)`;
  }
  stats.payoutsWaiting += q.get("SELECT COUNT(*) n FROM payouts WHERE address=? AND status IN ('queued','approved')", address).n;
  // tidy up so the next sequence starts clean: its desks leave the engine, its unpaid requests are dropped
  for (const id of lineage) engine.active.delete(id);
  q.run("UPDATE payouts SET status='rejected' WHERE address=? AND status IN ('queued','approved','sending','review')", address);
  lines.push('end');
  stats.seqs++;
  return { lines, out };
}

// ---------- run ----------
const runs = [];
for (let i = 0; i < SEEDS; i++) runs.push(await runJs(i, SEED0 + i));

const input = runs.map((x) => x.lines.join('\n')).join('\n') + '\n';
const res = spawnSync(EXE, [], { input, encoding: 'utf8', maxBuffer: 1 << 28 });
if (res.status !== 0) { console.error(res.stderr || res.error); process.exit(2); }
const lean = res.stdout.split('\n').filter(Boolean);

const COLS = ['ok', 'status', 'phase', 'desk', 'balance', 'dayOpen', 'dayFlow', 'szi', 'dailyFloor', 'totalFloor', 'reserve', 'payouts', 'paidOut', 'gross', 'trader', 'firm', 'reserved', 'holdShort'];
let k = 0, bad = 0, compared = 0;
for (let s = 0; s < runs.length; s++) {
  const { lines, out } = runs[s];
  const evs = ['(open)', ...lines.slice(1, -1)];
  for (let j = 0; j < out.length; j++, k++) {
    compared++;
    if (lean[k] === out[j]) continue;
    bad++;
    if (bad <= 5) {
      const a = out[j].split(' '), b = (lean[k] || '').split(' ');
      const diff = COLS.map((c, i) => (a[i] !== b[i] ? `${c}: js=${a[i]} lean=${b[i]}` : null)).filter(Boolean).join(', ');
      console.log(`MISMATCH seed ${SEED0 + s}, step ${j} (${evs[j]}): ${diff}`);
      if (bad === 1) console.log('  sequence:\n    ' + lines.join('\n    '));
    }
  }
}
if (lean.length !== compared) { console.log(`line count differs: js ${compared}, lean ${lean.length}`); bad++; }

console.log(`sequences ${stats.seqs} (holder desks ${stats.holder}), events ${stats.events}, states compared ${compared}`);
console.log(`trades filled ${stats.trades}, events refused by the engine ${stats.rejected}`);
console.log(`evaluations passed ${stats.passed}, desks breached ${stats.breached}, holder desks closed on a sell ${stats.closed}, paused holder-desk states ${stats.paused}`);
console.log(`payout requests accepted ${stats.payoutRequests} (Direct ${stats.direct}), paid ${stats.payoutsPaid}, still waiting on the reserve at the end ${stats.payoutsWaiting}`);
if (stats.short || stats.firmShort) {
  console.log(`FINDING: of ${stats.payoutRequests} payout requests, ${stats.short} paid the trader $0.000001 under the exact 80% (rounded down) and ${stats.firmShort} put`);
  console.log(`         the firm share $0.000001 under gross - trader: payouts.js round6() in floating point, so trader + firm can be gross - $0.000001.`);
  console.log(`         ${STRICT ? 'Counted as mismatches (--strict).' : 'These $0.000001 shortfalls are added back before comparing; --strict counts them.'}`);
  console.log(`         e.g. ${stats.shortExample}`);
}
fs.rmSync(tmp, { recursive: true, force: true });
if (bad) { console.log(`FAIL: ${bad} state(s) differ`); process.exit(1); }
console.log(`PASS: the Lean model and the Mintdesk engine agree on all ${compared} states${stats.short || stats.firmShort ? ' (after adding back the $0.000001 shortfalls above)' : ''}`);
