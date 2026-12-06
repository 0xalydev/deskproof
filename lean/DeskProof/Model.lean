/-
  DeskProof.Model — one Mintdesk desk, as integers.

  Units
  * money: micro-USD (`Int`, 1 USD = 1_000_000)
  * prices: micro-USD per unit of the traded market
  * time: hours (`Nat`)
  * plan percentages: basis points (1% = 100 bps); trading and funding rates: ppm

  The model follows Mintdesk's engine (`src/engine/engine.js`, `src/engine/plans.js`,
  `src/services/payouts.js`, `src/services/holderdesk.js`) for one cross-margin market with
  market orders. What it leaves out is listed in the README.
-/
namespace DeskProof

inductive Phase where
  | eval
  | funded
  deriving DecidableEq, Repr, Inhabited

inductive Status where
  | active
  | breached
  | passed
  | closed
  deriving DecidableEq, Repr, Inhabited

/-- Plan rules (plans.js). `targetBps = 0`: no target (Direct). `maxBps = 0`: no payout maximum. -/
structure Plan where
  key : Nat
  dailyBps : Int
  totalBps : Int
  targetBps : Int
  minMicro : Int
  minBps : Int
  maxBps : Int
  waitH : Nat
  coolH : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Direct: funded from the start, 3% / 6% floors, payouts 1%–5% of starting capital, 120 h wait and cooldown. -/
def Plan.direct  : Plan := ⟨0, 300, 600,    0,          0, 100, 500, 120, 120⟩
/-- One-Step Classic: 10% target, 3% / 6% floors, payouts from $25. -/
def Plan.classic : Plan := ⟨1, 300, 600, 1000, 25_000_000,   0,   0,   0,   0⟩
/-- One-Step Lean: 12% target, 3% / 5% floors, payouts from $25. -/
def Plan.lean    : Plan := ⟨2, 300, 500, 1200, 25_000_000,   0,   0,   0,   0⟩
/-- One-Step Sprint: 9% target, 3% / 3% floors, payouts from $25. -/
def Plan.sprint  : Plan := ⟨3, 300, 300,  900, 25_000_000,   0,   0,   0,   0⟩

def Plan.ofKey : Nat → Plan
  | 0 => .direct
  | 1 => .classic
  | 2 => .lean
  | _ => .sprint

/-- The four paid plans. -/
def Plan.Known (p : Plan) : Prop :=
  p = .direct ∨ p = .classic ∨ p = .lean ∨ p = .sprint

theorem Plan.ofKey_known (k : Nat) : (Plan.ofKey k).Known := by
  unfold Plan.ofKey Plan.Known
  split <;> simp

/-- One market, cross margin, a deep book `half` either side of the mark. -/
structure Mkt where
  mark : Int
  half : Int
  takerPpm : Int
  fundPpm : Int
  lev : Int
  deriving Repr, Inhabited

/-- Taker fee = size × price × rate. -/
def Mkt.fee (m : Mkt) (sz px : Int) : Int := sz * px * m.takerPpm / 1000000

/-- A payout request: gross claim, trader share (80%, rounded down), firm share, and the amount
    moved out of the trading balance (all profit above starting capital). -/
structure Payout where
  gross : Int
  trader : Int
  firm : Int
  reserved : Int
  deriving DecidableEq, Repr, Inhabited

/-- Holder desk state: the USD value (in cents) the wallet must keep, and the token count
    (micro-tokens) last seen while the holding was enough. -/
structure Hold where
  reqCents : Int
  baseline : Option Int
  deriving DecidableEq, Repr, Inhabited

structure Desk where
  id : Nat
  parent : Option Nat
  plan : Plan
  phase : Phase
  status : Status
  initial : Int
  balance : Int
  dayOpen : Int
  dayFlow : Int
  /-- signed position size (units) -/
  szi : Int
  /-- signed cost basis of the position: Σ size × fill price (= szi × average entry) -/
  cost : Int
  firstTrade : Option Nat
  lastPayout : Option Nat
  payouts : Nat
  paidOut : Int
  pending : Option Payout
  holder : Option Hold
  holdShort : Bool
  deriving Repr, Inhabited

namespace Desk

/-- A new desk: balance and opening balance equal the starting capital. -/
def fresh (id : Nat) (parent : Option Nat) (plan : Plan) (phase : Phase) (size : Int)
    (holder : Option Hold) : Desk :=
  { id, parent, plan, phase, status := .active, initial := size, balance := size,
    dayOpen := size, dayFlow := 0, szi := 0, cost := 0, firstTrade := none,
    lastPayout := none, payouts := 0, paidOut := 0, pending := none, holder,
    holdShort := false }

def upnl (d : Desk) (m : Mkt) : Int := d.szi * m.mark - d.cost
def equity (d : Desk) (m : Mkt) : Int := d.balance + d.upnl m

/-- Daily floor × 10000:  (1 − daily%) × opening balance + today's signed payout movements. -/
def dailyX (d : Desk) : Int := d.dayOpen * (10000 - d.plan.dailyBps) + d.dayFlow * 10000
/-- Total floor × 10000:  (1 − total%) × starting capital. -/
def totalX (d : Desk) : Int := d.initial * (10000 - d.plan.totalBps)
/-- The active floor × 10000: the higher of the two. -/
def floorX (d : Desk) : Int := max d.dailyX d.totalX

/-- Target equity × 10000 (evaluations only). -/
def targetX (d : Desk) : Int := d.initial * (10000 + d.plan.targetBps)

/-- Taker fee to close the whole position at the mark. -/
def closeCost (d : Desk) (m : Mkt) : Int := m.fee (d.szi.natAbs : Int) m.mark

def sgn (x : Int) : Int := if 0 < x then 1 else if x < 0 then -1 else 0

/-- One market fill of signed size `q` (q > 0 buys at the ask, q < 0 sells at the bid). -/
def fill (d : Desk) (m : Mkt) (q : Int) (now : Nat) : Desk :=
  let px := if 0 < q then m.mark + m.half else m.mark - m.half
  let f := m.fee (q.natAbs : Int) px
  let ft := match d.firstTrade with
    | some t => some t
    | none => some now
  if d.szi = 0 ∨ sgn d.szi = sgn q then
    { d with balance := d.balance - f, firstTrade := ft, szi := d.szi + q, cost := d.cost + q * px }
  else if d.szi.natAbs ≤ q.natAbs then
    -- the whole position closes; anything left opens a new one at px
    let nz := d.szi + q
    { d with balance := d.balance - f + (d.szi * px - d.cost), firstTrade := ft, szi := nz,
             cost := nz * px }
  else
    -- partial close: the closed part takes its share of the cost basis (rounded)
    let nz := d.szi + q
    let keep := d.cost * nz / d.szi
    { d with balance := d.balance - f + ((d.szi - nz) * px - (d.cost - keep)), firstTrade := ft,
             szi := nz, cost := keep }

/-- Size that adds exposure. -/
def opening (d : Desk) (q : Int) : Int :=
  if d.szi = 0 ∨ sgn d.szi = sgn q then (q.natAbs : Int)
  else max 0 ((q.natAbs : Int) - (d.szi.natAbs : Int))

/-- The order only reduces the position (holder desks may always do this). -/
def reduces (d : Desk) (q : Int) : Prop :=
  d.szi ≠ 0 ∧ sgn d.szi ≠ sgn q ∧ q.natAbs ≤ d.szi.natAbs

instance (d : Desk) (q : Int) : Decidable (d.reduces q) := by unfold reduces; infer_instance

/-- Margin check, × leverage:  need ≤ available + $0.000001. -/
def marginOk (d : Desk) (m : Mkt) (q : Int) : Prop :=
  d.opening q ≤ 0 ∨
  d.opening q * m.mark + m.lev * m.fee (q.natAbs : Int) m.mark
    ≤ m.lev * d.equity m - (d.szi.natAbs : Int) * m.mark + m.lev

instance (d : Desk) (m : Mkt) (q : Int) : Decidable (d.marginOk m q) := by
  unfold marginOk; infer_instance

/-- A market order that may add exposure (placeOrder, not reduce-only). -/
def trade (d : Desk) (m : Mkt) (q : Int) (now : Nat) : Option Desk :=
  if d.status ≠ .active then none
  else if q = 0 then none
  else if (q.natAbs : Int) * m.mark < 10000000 then none        -- $10 minimum order value
  else if d.holder.isSome ∧ d.holdShort = true ∧ ¬ d.reduces q then none
  else if ¬ d.marginOk m q then none
  else some (d.fill m q now)

/-- Close the whole position at market (closePosition, reduce-only). -/
def close (d : Desk) (m : Mkt) (now : Nat) : Option Desk :=
  if d.status ≠ .active then none
  else if d.szi = 0 then none
  else some (d.fill m (-d.szi) now)

/-- One hourly funding payment (positive rate: longs pay). -/
def fundHour (d : Desk) (m : Mkt) : Desk :=
  { d with balance := d.balance - d.szi * m.mark * m.fundPpm / 1000000 }

def fundHours (m : Mkt) : Nat → Desk → Desk
  | 0, d => d
  | n + 1, d => fundHours m n (d.fundHour m)

/-- 24 hours pass: 24 funding payments, then the 00:00 UTC reset of the opening balance. -/
def newDay (d : Desk) (m : Mkt) : Desk :=
  if d.status ≠ .active then d
  else
    let d' := fundHours m 24 d
    { d' with dayOpen := d'.balance, dayFlow := 0 }

/-- Payout wait (Direct: 120 h after the first trade, then 120 h after the last payout). -/
def waitOk (d : Desk) (now : Nat) : Prop :=
  d.plan.waitH = 0 ∨
  match d.firstTrade, d.lastPayout with
  | none, _ => False
  | some _, some l => l + d.plan.coolH ≤ now
  | some t, none => t + d.plan.waitH ≤ now

instance (d : Desk) (now : Nat) : Decidable (d.waitOk now) := by
  unfold waitOk; split <;> infer_instance

def minClaim (d : Desk) : Int := max d.plan.minMicro (d.plan.minBps * d.initial / 10000)

/-- The claim: all eligible profit, capped at the plan maximum (Direct: 5% of starting capital). -/
def claim (d : Desk) (profit : Int) : Int :=
  max 0 (if 0 < d.plan.maxBps then min profit (d.plan.maxBps * d.initial / 10000) else profit)

/-- The payout for a given profit. Trader 80% rounded down to the micro-dollar, firm the rest. -/
def payoutOf (d : Desk) (profit : Int) : Payout :=
  let c := d.claim profit
  let t := c * 8 / 10
  ⟨c, t, c - t, c + max 0 (profit - c)⟩

/-- A payout request (eligibility + reserve). Returns none when it is refused. -/
def request (d : Desk) (m : Mkt) (now : Nat) : Option (Desk × Payout) :=
  if d.phase ≠ .funded then none                -- evaluation profit is never paid
  else if d.status ≠ .active then none
  else if d.szi ≠ 0 then none                   -- close all positions first
  else if d.pending.isSome then none            -- one request at a time
  else if ¬ d.waitOk now then none
  else if d.balance - d.initial < d.minClaim then none
  else if d.equity m * 10000 ≤ d.floorX then none
  else
    let po := d.payoutOf (d.balance - d.initial)
    some ({ d with balance := d.balance - po.reserved, dayFlow := d.dayFlow - po.reserved,
                   pending := some po }, po)

/-- The payout reached the trader. -/
def settle (d : Desk) (now : Nat) : Desk :=
  match d.pending with
  | none => d
  | some po => { d with pending := none, lastPayout := some now, payouts := d.payouts + 1,
                        paidOut := d.paidOut + po.trader }

/-- Close the position at the book (taker), as a forced exit. -/
def flatten (d : Desk) (m : Mkt) : Desk :=
  if d.szi = 0 then d
  else
    let px := if 0 < d.szi then m.mark - m.half else m.mark + m.half
    { d with balance := d.balance - m.fee (d.szi.natAbs : Int) px + (d.szi * px - d.cost),
             szi := 0, cost := 0 }

/-- End a desk: positions closed, status set. -/
def finish (d : Desk) (m : Mkt) (s : Status) : Desk := { d.flatten m with status := s }

inductive Verdict where
  | none
  | breach
  | pass
  deriving DecidableEq, Repr

/-- The engine tick: equity at or below a floor ends the desk; an evaluation whose equity,
    after the fee to close every position, reaches the target passes. -/
def verdict (d : Desk) (m : Mkt) : Verdict :=
  if d.status ≠ .active then .none
  else if d.equity m * 10000 ≤ d.floorX then .breach
  else if d.phase = .eval ∧ 0 < d.plan.targetBps ∧ d.targetX ≤ (d.equity m - d.closeCost m) * 10000
    then .pass
  else .none

/-! ## Holder desks -/

inductive Judge where
  | ok
  | short
  | sold
  deriving DecidableEq, Repr

/-- holderdesk.js `judge`: tokens in micro-tokens (1e-6 noise allowance), value in cents. -/
def judge (h : Hold) (tokens usdCents : Int) : Judge :=
  if tokens ≤ 1 then .sold
  else if h.reqCents ≤ usdCents then .ok
  else match h.baseline with
    | some b => if tokens + 1 < b then .sold else .short
    | none => .short

/-- A holding reading: sold → the desk closes; short → opening trades pause; ok → resumes. -/
def watch (d : Desk) (m : Mkt) (tokens usdCents : Int) : Desk :=
  match d.holder with
  | none => d
  | some h =>
    if d.status ≠ .active then d
    else match judge h tokens usdCents with
      | .sold => d.finish m .closed
      | .short => { d with holdShort := true }
      | .ok => { d with holdShort := false, holder := some { h with baseline := some tokens } }

end Desk

/-- Holder-desk ladder: $50 → $5K, $100 → $10K, $250 → $25K (value in cents, size in micro-USD). -/
def tierFor (usdCents : Int) : Option (Int × Int) :=
  if 25000 ≤ usdCents then some (25000, 25000000000)
  else if 10000 ≤ usdCents then some (10000, 10000000000)
  else if 5000 ≤ usdCents then some (5000, 5000000000)
  else none

end DeskProof
