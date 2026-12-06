# DeskProof

**Experimental.** A Lean 4 formal model of the [Mintdesk](https://mintdesk.world) prop-firm rules, with
machine-checked proofs about the model and a differential test that runs the same random event
sequences through the compiled model and through Mintdesk's real JavaScript engine.

The proofs are about the model. They are not a proof about the live server: the differential test is
the bridge between the two, and it is a test, not a proof. Unaudited.

## What is proven

Lean core only (no Mathlib), no `sorry`, and `#print axioms` shows only Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) for every theorem. Money is in integer micro-USD.

| # | Property | Theorems (`lean/DeskProof/Theorems.lean`) |
|---|---|---|
| 1 | **The total floor never moves.** It is (1 − total%) × starting capital, and no event changes it: not profit, not a new day, not a payout, not passing. Ended desks are never modified. | `total_floor_never_moves`, `total_floor_ops` |
| 2 | **A payout never exceeds eligible realized profit.** The desk must be flat; gross ≤ balance − starting capital; trader share ≤ gross. Direct: gross between 1% and 5% of starting capital. One-Step: all profit, from $25. | `payout_within_profit`, `direct_payout_band`, `onestep_payout_all` |
| 3 | **Trader share + firm share = gross payout, exactly.** Trader share is 80% rounded down to the micro-dollar. | `payout_split_exact` |
| 4 | **Evaluation profit is never paid.** A request on an evaluation is refused, and in every reachable state every evaluation desk has been paid nothing and has nothing pending. | `eval_request_refused`, `eval_never_paid` |
| 5 | **A breach always ends the desk.** Equity at or below either floor ends the desk as breached with no position left; after every event, a desk that is still active is strictly above both floors; an ended desk never reopens or moves. | `breach_ends_desk`, `active_above_floors`, `ended_is_final` |
| 6 | **A passed evaluation creates exactly one funded desk** (same plan, same starting capital, fresh balance), and every other desk has none. The target counts only after the fee to close every position. | `pass_opens_funded`, `passed_eval_one_funded`, `target_after_closing_fee` |
| 7 | **The reserve ledger is conserved.** Each event: reserve after = reserve before + fees in − payouts out. In every reachable state: reserve = opening reserve + all fees in − all payouts out, and it is never negative (a payout waits until the reserve holds it). | `reserve_ledger_step`, `reserve_ledger` |
| + | Daily floor = (1 − daily%) × opening balance + today's signed payout movements; a new UTC day resets it; a payout request lowers balance and daily floor by the same amount. | `daily_floor_def`, `new_day_resets`, `payout_keeps_daily_room` |
| + | Holder desks: tokens leaving the wallet below the tier closes the desk; a price fall alone only pauses it; while paused nothing new opens; closing is always allowed. | `holder_sold_closes`, `holder_price_fall_pauses`, `holder_short_blocks_opening`, `holder_can_close` |

"Every reachable state" means every state reachable from buying a desk or claiming a holder desk by
any sequence of events (trades, closes, price moves, days, payout requests, holder-wallet readings).
`lean/DeskProof/Examples.lean` also checks the worked examples from Mintdesk's docs ("Loss floors")
with the Lean kernel.

## What is not proven

- **The live server.** The proofs cover the Lean model. Whether the server behaves like the model is
  only tested (below), on the paths the test drives.
- **Parts of the engine the model leaves out:** limit orders, take-profit / stop-loss, isolated margin,
  more than one market at a time, liquidation (the test market is set so the floors always come first),
  Floor Guard, Direct 90-day expiry, account credit payouts, referral commissions, the team /
  insurance sweep out of the reserve, discounts, the token burn, checkout and the chain itself.
- **Partial closes.** The model rounds the cost basis of a partly closed position to the micro-dollar;
  the engine uses a floating-point average price. The differential test only closes whole positions.
- **Prices, fees and funding in general.** The test uses prices in whole cents and fee / funding rates
  in multiples of 0.01%, so every amount is a whole number of micro-dollars in both. With other values
  the engine's floating-point results and the model's integers can differ in the last decimal.

## The differential test

`diff/run.mjs` imports Mintdesk's own `engine.js`, `payouts.js` and `holderdesk.js` from the Mintdesk
folder (read-only; nothing in that folder is written) and drives them with random sequences:
market orders (open, add, close, flip), price moves, 24-hour clock jumps (24 funding payments, then
the 00:00 UTC reset), payout requests followed by the payout processor, and holder-wallet readings
(price changes, partial sells, buys, selling everything). The engine tick runs after every event.
The same sequences then go through the compiled Lean model (`deskproof-model`), and after every event
both must report the same: accepted / refused, status, phase, which desk of the lineage, balance,
opening balance, today's payout movements, position size, daily floor, total floor, reserve, payouts
paid, amount paid, and the last request's gross / trader / firm / reserved amounts, and the holder pause flag.

The engine runs isolated: a temporary database, no `.env` file read (keys and RPC URLs never load),
RPC / Phoenix / Jupiter addresses pointed at `127.0.0.1:9`, the clock mocked, and the USDC sender
replaced by a ledger entry. No transaction is ever built or sent.

A default run (600 sequences × 60 events) compares about 36,600 states and includes passed
evaluations, breaches, holder desks closed on a sell, paused holder desks, Direct payouts after the
120-hour wait, and payouts that wait for the reserve.

### Finding: payout rounding ($0.000001)

The test found one difference. Mintdesk's docs say the trader receives 80% of the gross claim, rounded
down to six USDC decimals, and the model does exactly that. The engine computes it as
`round6(claim * traderSplit)` and the firm share as `round6(claim - traderAmount)` in floating point.
When the exact result is already a whole micro-dollar, the floating-point product can land just below
it and `round6` drops one micro-dollar. In a default run, a few payouts pay the trader $0.000001 less
than the exact 80%, and several more put the firm share $0.000001 low, so trader + firm can be
gross − $0.000001 in the engine (the missing micro-dollar stays in the reserve).

By default the test measures each payout's shortfall from the engine's own numbers, prints it as a
FINDING, adds back exactly $0.000001 where that is the shortfall, and compares everything else exactly.
`STRICT=1` (or `--strict`) counts these as failures instead. A fix would be to compute the split in
integer micro-USD (for example `traderMicro = Math.floor(claimMicro * 8 / 10)`, `firmMicro =
claimMicro - traderMicro`); DeskProof does not change Mintdesk.

## Run it

Requirements: [elan](https://github.com/leanprover/elan) (the toolchain in `lean/lean-toolchain` is
installed on first build), Node.js 22.5 or newer, bash (Git Bash on Windows). For step 4, the Mintdesk
folder with its `node_modules`, next to this repo as `../mintdesk-solana` or given as `MINTDESK_DIR`.

```bash
./scripts/verify.sh                                # build, audit, model scenarios, differential test
SEEDS=2000 STEPS=80 ./scripts/verify.sh            # a longer differential run
STRICT=1 ./scripts/verify.sh                       # count the $0.000001 rounding as a failure
MINTDESK_DIR=/path/to/mintdesk-solana ./scripts/verify.sh
```

Without the Mintdesk folder, step 4 is skipped (GitHub Actions runs steps 1–3).

## Layout

```
lean/DeskProof/Model.lean       desk, plans, floors, target, trades, funding, payouts, holder desks
lean/DeskProof/System.lean      lineage (evaluation → funded), events, payout processor, tick, reserve
lean/DeskProof/Lemmas.lean      what each operation leaves unchanged
lean/DeskProof/Invariants.lean  invariants of every reachable state
lean/DeskProof/Theorems.lean    the properties above
lean/DeskProof/Examples.lean    the docs' worked examples, checked by the kernel
lean/Check.lean                 #print axioms for every theorem
lean/Main.lean                  deskproof-model: replays event sequences, prints each state
diff/run.mjs                    the differential test
diff/scenarios.*                fixed model scenarios and their expected output
scripts/verify.sh               runs everything
```

### Units and conventions

Money in micro-USD (`Int`), prices in micro-USD per unit, plan percentages in basis points, fee and
funding rates in ppm, time in hours, holder holdings in micro-tokens and cents. Floors are kept
multiplied by 10,000 so they stay exact integers.

Plans as modelled (from Mintdesk's `plans.js`): Direct 3% / 6% floors, payouts 1–5% after 120 h;
One-Step Classic 10% target, 3% / 6%; Lean 12%, 3% / 5%; Sprint 9%, 3% / 3%; One-Step payouts from
$25. Holder ladder: $50 → $5K, $100 → $10K, $250 → $25K, as a One-Step Classic evaluation.

## License

Apache-2.0. See [LICENSE](LICENSE).
