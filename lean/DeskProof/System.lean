/-
  DeskProof.System — a desk's lineage (evaluation → funded desk), the market, the clock and the
  reserve ledger, driven by events. One `step` = the event, then the payout processor, then
  the engine tick, which is the order the differential test drives the real engine in.
-/
import DeskProof.Model

namespace DeskProof

inductive Ev where
  /-- market order of signed size q -/
  | trade (q : Int)
  /-- close the whole position -/
  | close
  /-- new mark price -/
  | price (mark : Int)
  /-- 24 hours pass -/
  | day
  /-- payout request -/
  | payout
  /-- holder wallet reading: micro-tokens, value in cents -/
  | hold (tokens usdCents : Int)
  deriving Repr, Inhabited

structure Sys where
  /-- ended desks of this lineage, oldest first -/
  done : List Desk
  /-- the desk being traded -/
  cur : Desk
  nextId : Nat
  mkt : Mkt
  now : Nat
  /-- reserve wallet (micro-USDC) -/
  reserve : Int
  start : Int
  feesIn : Int
  paidOutTotal : Int
  /-- the most recent payout request -/
  last : Option Payout
  /-- the holder wallet's current reading (micro-tokens, cents); unused for paid desks -/
  reading : Int × Int
  deriving Repr, Inhabited

namespace Sys

def all (s : Sys) : List Desk := s.done ++ [s.cur]

/-- A paid desk: the access fee goes into the reserve. Direct starts funded, One-Step as an evaluation. -/
def buy (plan : Plan) (size fee start : Int) (m : Mkt) : Sys :=
  { done := [], cur := Desk.fresh 0 none plan (if plan.targetBps = 0 then .funded else .eval) size none,
    nextId := 1, mkt := m, now := 0, reserve := start + fee, start, feesIn := fee,
    paidOutTotal := 0, last := none, reading := (0, 0) }

/-- A free holder desk (One-Step Classic evaluation sized by the holding; nothing paid in). -/
def claimHolder (tokens usdCents start : Int) (m : Mkt) : Option Sys :=
  match tierFor usdCents with
  | none => none
  | some (req, size) =>
    some { done := [], cur := Desk.fresh 0 none .classic .eval size
                                (some ⟨req, some tokens⟩),
           nextId := 1, mkt := m, now := 0, reserve := start, start, feesIn := 0,
           paidOutTotal := 0, last := none, reading := (tokens, usdCents) }

/-- Holder desks: an order that could add exposure first re-reads the wallet (holderdesk.js
    `assertHolding`), which can pause the desk, resume it, or close it. -/
def gate (s : Sys) (q : Int) : Desk :=
  if s.cur.holder.isSome ∧ s.cur.status = .active ∧ q ≠ 0 ∧ ¬ s.cur.reduces q then
    s.cur.watch s.mkt s.reading.1 s.reading.2
  else s.cur

/-- The event itself. The flag says whether the engine accepted it. -/
def apply (s : Sys) : Ev → Sys × Bool
  | .trade q => match (s.gate q).trade s.mkt q s.now with
    | some d => ({ s with cur := d }, true)
    | none => ({ s with cur := s.gate q }, false)
  | .close => match s.cur.close s.mkt s.now with
    | some d => ({ s with cur := d }, true)
    | none => (s, false)
  | .price p => ({ s with mkt := { s.mkt with mark := p } }, true)
  | .day => ({ s with cur := s.cur.newDay s.mkt, now := s.now + 24 }, true)
  | .payout => match s.cur.request s.mkt s.now with
    | some (d, po) => ({ s with cur := d, last := some po }, true)
    | none => (s, false)
  | .hold t u => ({ s with cur := s.cur.watch s.mkt t u, reading := (t, u) }, true)

/-- Payout processor: a requested payout is sent when the reserve holds the trader's amount. -/
def pay (s : Sys) : Sys :=
  match s.cur.pending with
  | none => s
  | some po =>
    if po.trader ≤ s.reserve then
      { s with cur := s.cur.settle s.now, reserve := s.reserve - po.trader,
               paidOutTotal := s.paidOutTotal + po.trader }
    else s

/-- The funded desk of a passed evaluation: same plan and starting capital. A holder desk's
    funded desk is a holder desk too, with no token baseline yet. -/
def child (s : Sys) : Desk :=
  Desk.fresh s.nextId (some s.cur.id) s.cur.plan .funded s.cur.initial
    (s.cur.holder.map fun h => { h with baseline := none })

/-- Engine tick: breach ends the desk; a passed evaluation is archived and its funded desk opens. -/
def tick (s : Sys) : Sys :=
  match s.cur.verdict s.mkt with
  | .none => s
  | .breach => { s with cur := s.cur.finish s.mkt .breached }
  | .pass => { s with done := s.done ++ [s.cur.finish s.mkt .passed], cur := s.child,
                      nextId := s.nextId + 1 }

def step (s : Sys) (e : Ev) : Sys := (s.apply e).1.pay.tick

/-- States reachable from a purchase or a holder claim. -/
inductive Reachable : Sys → Prop
  | buy (plan : Plan) (size fee start : Int) (m : Mkt) :
      plan.Known → 0 < size → 0 ≤ fee → 0 ≤ start → Reachable (buy plan size fee start m)
  | claim (t u start : Int) (m : Mkt) (s : Sys) :
      0 ≤ start → claimHolder t u start m = some s → Reachable s
  | step (s : Sys) (e : Ev) : Reachable s → Reachable (s.step e)

end Sys
end DeskProof
