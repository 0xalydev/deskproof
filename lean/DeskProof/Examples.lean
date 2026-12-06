/-
  DeskProof.Examples — the worked examples from Mintdesk's docs ("Loss floors"), checked by the
  Lean kernel (`decide`). A $25,000 desk; money in micro-USD, floors × 10000.
-/
import DeskProof.Model

namespace DeskProof
open Desk

private def usd (x : Int) : Int := x * 1000000
private def desk25k (p : Plan) : Desk := Desk.fresh 0 none p .eval (usd 25000) none

/-- Opening balance $25,000: daily floor $24,250. -/
example : (desk25k .classic).dailyX = usd 24250 * 10000 := by decide

/-- A $500 payout reserve the same day: balance and daily floor both drop $500. -/
example : ({ desk25k .classic with balance := usd 24500, dayFlow := -usd 500 }).dailyX
    = usd 23750 * 10000 := by decide

/-- Total floor: Direct / Classic $23,500, Lean $23,750, Sprint $24,250. -/
example : (desk25k .direct).totalX = usd 23500 * 10000 := by decide
example : (desk25k .classic).totalX = usd 23500 * 10000 := by decide
example : (desk25k .lean).totalX = usd 23750 * 10000 := by decide
example : (desk25k .sprint).totalX = usd 24250 * 10000 := by decide

/-- Opening balance $28,000 on a later day: daily floor $27,160, so equity of $27,000 is a breach
    even though it is far above the $23,500 total floor (`breach_ends_desk` then ends it). -/
example : ({ desk25k .classic with dayOpen := usd 28000 }).dailyX = usd 27160 * 10000 := by decide
example (m : Mkt) :
    ({ desk25k .classic with balance := usd 27000, dayOpen := usd 28000 }).equity m * 10000 ≤
      ({ desk25k .classic with balance := usd 27000, dayOpen := usd 28000 }).floorX := by
  simp only [equity, upnl, floorX, dailyX, totalX, desk25k, Desk.fresh, usd, Plan.classic]
  simp only [Int.zero_mul, Int.sub_zero, Int.add_zero]
  decide

/-- A Direct $10,000 payout is between $100 and $500 of profit; $800 of profit pays $500 gross,
    $400 to the trader. -/
example : (Desk.fresh 0 none .direct .funded (usd 10000) none).payoutOf (usd 800)
    = ⟨usd 500, usd 400, usd 100, usd 800⟩ := by decide

/-- Holder ladder: $50 → $5K, $100 → $10K, $250 → $25K, under $50 → no desk. -/
example : tierFor 5000 = some (5000, usd 5000) := by decide
example : tierFor 24999 = some (10000, usd 10000) := by decide
example : tierFor 4999 = none := by decide

end DeskProof
