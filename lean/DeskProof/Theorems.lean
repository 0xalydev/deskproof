/-
  DeskProof.Theorems — the properties DeskProof proves about the model.

  No `sorry`. `Check.lean` prints the axioms every theorem below depends on.
-/
import DeskProof.Invariants

namespace DeskProof
open Desk

/-! ## 1. The total floor never moves -/

/-- Across any event: desks already ended are never touched, and every desk with the current
    desk's id (the desk itself, or its archived copy once it passes) keeps the same total floor.
    The total floor is (1 − total%) × starting capital, and no operation changes either. -/
theorem total_floor_never_moves {s : Sys} (h : Lin s) (e : Ev) :
    (∀ d ∈ s.done, d ∈ (s.step e).done) ∧
    (∀ d ∈ (s.step e).all, d.id = s.cur.id → d.totalX = s.cur.totalX) := by
  obtain ⟨ad, an, af, _⟩ := apply_props s e
  obtain ⟨pd, pn, _, pf, _⟩ := pay_props (s.apply e).1
  have hf : s.cur.Frame (s.apply e).1.pay.cur := Frame.trans af pf
  have hdone : (s.apply e).1.pay.done = s.done := by rw [pd, ad]
  have hnext : (s.apply e).1.pay.nextId = s.nextId := by rw [pn, an]
  unfold Sys.step
  generalize hs2 : (s.apply e).1.pay = s2 at hf hdone hnext
  unfold Sys.tick
  split
  · refine ⟨fun d hd => by rw [hdone]; exact hd, ?_⟩
    intro d hd hid
    rcases mem_all.mp hd with hm | hm
    · rw [hdone] at hm; have := h.ids d hm; omega
    · subst hm; exact hf.totalX
  · refine ⟨fun d hd => by simp [hdone, hd], ?_⟩
    intro d hd hid
    simp only [Sys.all, List.mem_append, List.mem_singleton] at hd
    rcases hd with hm | hm
    · rw [hdone] at hm; have := h.ids d hm; omega
    · subst hm; exact (Frame.trans hf (finish_keeps s2.cur s2.mkt .breached).1.1).totalX
  · refine ⟨fun d hd => by simp [hdone, hd], ?_⟩
    intro d hd hid
    simp only [Sys.all, List.mem_append, List.mem_singleton] at hd
    rcases hd with (hm | hm) | hm
    · rw [hdone] at hm; have := h.ids d hm; omega
    · subst hm; exact (Frame.trans hf (finish_keeps s2.cur s2.mkt .passed).1.1).totalX
    · subst hm
      have := (child_fields s2).1
      have := h.curLt
      omega

/-- Every single desk operation keeps the total floor. -/
theorem total_floor_ops (d : Desk) (m : Mkt) (q : Int) (t : Nat) (tok usd : Int) (st : Status) :
    (d.fill m q t).totalX = d.totalX ∧ (d.newDay m).totalX = d.totalX ∧
    (d.watch m tok usd).totalX = d.totalX ∧ (d.finish m st).totalX = d.totalX ∧
    (d.settle t).totalX = d.totalX ∧
    (∀ d' po, d.request m t = some (d', po) → d'.totalX = d.totalX) :=
  ⟨(fill_keeps d m q t).1.1.totalX, (newDay_keeps d m).1.1.totalX,
   (watch_keeps d m tok usd).1.1.totalX, (finish_keeps d m st).1.1.totalX,
   (settle_frame d t).1.totalX, fun _ _ h => (request_frame h).1.totalX⟩

/-- The daily floor is (1 − daily%) × opening balance + today's signed payout movements, and a new
    UTC day resets it from the balance after funding. -/
theorem daily_floor_def (d : Desk) :
    d.dailyX = d.dayOpen * (10000 - d.plan.dailyBps) + d.dayFlow * 10000 := rfl

theorem new_day_resets (d : Desk) (m : Mkt) (h : d.status = .active) :
    (d.newDay m).dayOpen = (d.newDay m).balance ∧ (d.newDay m).dayFlow = 0 := by
  simp [newDay, h]

/-! ## 2–3. Payouts: never above eligible profit; the split is exact -/

/-- A payout claims realized profit only (no open position), never more than the profit above
    starting capital, and moves exactly that profit out of the trading balance. -/
theorem payout_within_profit {d d' : Desk} {m : Mkt} {t : Nat} {po : Payout}
    (h : d.request m t = some (d', po)) (hmin : 0 ≤ d.plan.minMicro) :
    d.szi = 0 ∧ 0 ≤ po.trader ∧ po.trader ≤ po.gross ∧ po.gross ≤ d.balance - d.initial ∧
    po.reserved = d.balance - d.initial ∧ d'.balance = d.initial := by
  obtain ⟨_, _, hz, _, _, hmc, _, rfl, rfl⟩ := request_spec h
  have h0 : 0 ≤ d.balance - d.initial := by
    have : d.plan.minMicro ≤ d.minClaim := by simp [minClaim]; omega
    omega
  refine ⟨hz, ?_⟩
  simp only [payoutOf, claim]
  split <;> omega

/-- Trader share + firm share = gross payout, exactly; the trader share is 80% rounded down to the
    micro-dollar. -/
theorem payout_split_exact {d d' : Desk} {m : Mkt} {t : Nat} {po : Payout}
    (h : d.request m t = some (d', po)) :
    po.trader + po.firm = po.gross ∧ po.trader * 10 ≤ po.gross * 8 ∧
    po.gross * 8 < po.trader * 10 + 10 := by
  obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := request_spec h
  simp only [payoutOf]
  omega

/-- Direct desks: every payout is between 1% and 5% of starting capital. -/
theorem direct_payout_band {d d' : Desk} {m : Mkt} {t : Nat} {po : Payout}
    (h : d.request m t = some (d', po)) (hp : d.plan = .direct) (hi : 0 ≤ d.initial) :
    d.initial / 100 ≤ po.gross ∧ po.gross ≤ d.initial * 5 / 100 := by
  obtain ⟨_, _, _, _, _, hmc, _, rfl, rfl⟩ := request_spec h
  simp only [minClaim, hp, Plan.direct] at hmc
  simp only [payoutOf, claim, hp, Plan.direct]
  omega

/-- One-Step funded desks: the whole profit is claimed, from $25, with no maximum. -/
theorem onestep_payout_all {d d' : Desk} {m : Mkt} {t : Nat} {po : Payout}
    (h : d.request m t = some (d', po)) (hp : d.plan = .classic ∨ d.plan = .lean ∨ d.plan = .sprint) :
    po.gross = d.balance - d.initial ∧ 25000000 ≤ po.gross := by
  obtain ⟨_, _, _, _, _, hmc, _, rfl, rfl⟩ := request_spec h
  rcases hp with hp | hp | hp <;>
  · simp only [minClaim, hp, Plan.classic, Plan.lean, Plan.sprint] at hmc
    simp only [payoutOf, claim, hp, Plan.classic, Plan.lean, Plan.sprint]
    omega

/-- A payout request lowers the balance and today's floor by the same amount: the room above the
    daily floor does not change. -/
theorem payout_keeps_daily_room {d d' : Desk} {m : Mkt} {t : Nat} {po : Payout}
    (h : d.request m t = some (d', po)) :
    d'.equity m * 10000 - d'.dailyX = d.equity m * 10000 - d.dailyX ∧
    d'.totalX = d.totalX := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := request_spec h
  simp only [equity, upnl, dailyX, totalX]
  constructor
  · omega
  · trivial

/-! ## 4. Evaluation profit is never paid -/

theorem eval_request_refused (d : Desk) (m : Mkt) (t : Nat) (h : d.phase = .eval) :
    d.request m t = none := by
  simp [request, h]

/-- In every reachable state, every evaluation desk (active, breached or passed) has been paid
    nothing and has nothing waiting to be paid. -/
theorem eval_never_paid {s : Sys} (hr : Sys.Reachable s) :
    ∀ d ∈ s.all, d.phase = .eval → d.paidOut = 0 ∧ d.payouts = 0 ∧ d.pending = none := by
  intro d hd hev
  have := (reachable_inv hr).1.evalClean d hd hev
  exact ⟨this.2.1, this.2.2, this.1⟩

/-! ## 5. A breach always ends the desk -/

/-- Equity at or below either floor: the tick ends the desk as breached with no position left. -/
theorem breach_ends_desk (s : Sys) (ha : s.cur.status = .active)
    (hb : s.cur.equity s.mkt * 10000 ≤ s.cur.floorX) :
    s.tick.cur.status = .breached ∧ s.tick.cur.szi = 0 ∧ s.tick.cur.id = s.cur.id := by
  have hv : s.cur.verdict s.mkt = .breach := by simp [verdict, ha, hb]
  unfold Sys.tick
  rw [hv]
  have := finish_keeps s.cur s.mkt .breached
  exact ⟨this.2.1, this.2.2, this.1.1.1⟩

/-- After every event, a desk that is still active is strictly above both floors. -/
theorem active_above_floors {s : Sys} (hr : Sys.Reachable s) (e : Ev)
    (ha : (s.step e).cur.status = .active) :
    (s.step e).cur.floorX < (s.step e).cur.equity (s.step e).mkt * 10000 := by
  have h := (reachable_inv hr).1
  obtain ⟨_, _, af, _⟩ := apply_props s e
  obtain ⟨_, _, _, pf, _⟩ := pay_props (s.apply e).1
  have hf : s.cur.Frame (s.apply e).1.pay.cur := Frame.trans af pf
  have hk : (s.apply e).1.pay.cur.plan.Known := by rw [hf.2.2.1]; exact h.known
  have hp : 0 < (s.apply e).1.pay.cur.initial := by rw [hf.2.2.2.2]; exact h.pos
  unfold Sys.step at ha ⊢
  generalize (s.apply e).1.pay = s2 at hk hp ha ⊢
  unfold Sys.tick at ha ⊢
  split
  · rename_i hv; rw [hv] at ha; exact verdict_none hv ha
  · rename_i hv; rw [hv] at ha; simp [(finish_keeps s2.cur s2.mkt .breached).2.1] at ha
  · obtain ⟨_, _, cpl, _, _, cin, cbal, cdo, cdf, csz, ccost, _, _⟩ := child_fields s2
    simp only [floorX, dailyX, totalX, equity, upnl, cin, cbal, cdo, cdf, csz, ccost, cpl]
    rcases hk with hk | hk | hk | hk <;> rw [hk] <;> simp [Plan.direct, Plan.classic, Plan.lean,
      Plan.sprint] <;> omega

/-- An ended desk stays ended: no event reopens it, trades on it, or moves it. -/
theorem ended_is_final (s : Sys) (e : Ev) (h : s.cur.status ≠ .active) :
    (s.step e).cur.status = s.cur.status ∧ (s.step e).cur.id = s.cur.id ∧
    (s.step e).cur.szi = s.cur.szi ∧ (s.step e).cur.balance = s.cur.balance := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hsame⟩ := apply_props s e
  have h1 := hsame h
  obtain ⟨_, _, _, pf, pst, psz, _⟩ := pay_props (s.apply e).1
  unfold Sys.step
  have hst2 : (s.apply e).1.pay.cur.status ≠ .active := by rw [pst, h1]; exact h
  have hv := verdict_ended (m := (s.apply e).1.pay.mkt) hst2
  unfold Sys.tick
  rw [hv]
  have hbal : (s.apply e).1.pay.cur.balance = (s.apply e).1.cur.balance := by
    unfold Sys.pay; split
    · rfl
    · split
      · exact (settle_frame _ _).2.2.2
      · rfl
  refine ⟨by rw [pst, h1], by rw [pf.1, h1], by rw [psz, h1], by rw [hbal, h1]⟩

/-! ## 6. A passed evaluation creates exactly one funded desk -/

/-- Passing archives the evaluation and opens its funded desk: same plan, same starting capital,
    a fresh balance, no profit carried over. -/
theorem pass_opens_funded (s : Sys) (hv : s.cur.verdict s.mkt = .pass) :
    s.tick.done = s.done ++ [s.cur.finish s.mkt .passed] ∧
    s.tick.cur.parent = some s.cur.id ∧ s.tick.cur.phase = .funded ∧
    s.tick.cur.status = .active ∧ s.tick.cur.plan = s.cur.plan ∧
    s.tick.cur.initial = s.cur.initial ∧ s.tick.cur.balance = s.cur.initial := by
  unfold Sys.tick
  rw [hv]
  obtain ⟨_, cpar, cpl, cph, cst, cin, cbal, _⟩ := child_fields s
  exact ⟨rfl, cpar, cph, cst, cpl, cin, cbal⟩

/-- In every reachable state, each passed evaluation has exactly one desk opened from it, and
    every other desk has none. -/
theorem passed_eval_one_funded {s : Sys} (hr : Sys.Reachable s) :
    ∀ d ∈ s.all, kids s.all d.id = if d.phase = .eval ∧ d.status = .passed then 1 else 0 :=
  (reachable_inv hr).1.kidsOk

/-- The evaluation target counts only after the fee to close every open position. -/
theorem target_after_closing_fee (d : Desk) (m : Mkt) (hv : d.verdict m = .pass) :
    d.phase = .eval ∧ d.targetX ≤ (d.equity m - d.closeCost m) * 10000 :=
  ⟨(verdict_pass hv).2.2.1, (verdict_pass hv).2.2.2.2⟩

/-! ## 7. The reserve ledger is conserved -/

/-- Each event: reserve after = reserve before + fees in − payouts out. -/
theorem reserve_ledger_step (s : Sys) (e : Ev) :
    (s.step e).reserve = s.reserve + ((s.step e).feesIn - s.feesIn) -
      ((s.step e).paidOutTotal - s.paidOutTotal) := by
  obtain ⟨_, _, _, _, _, ar, _, af, ap, _⟩ := apply_props s e
  obtain ⟨_, _, _, _, _, _, _, _, pf, pr, _⟩ := pay_props (s.apply e).1
  obtain ⟨tr, _, tf, tp⟩ := tick_ledger (s.apply e).1.pay
  unfold Sys.step
  rw [tr, tf, tp, pr, pf, ar, af, ap]
  omega

/-- In every reachable state: reserve = opening reserve + all fees in − all payouts out, and the
    reserve is never negative (a payout waits until the reserve holds it). -/
theorem reserve_ledger {s : Sys} (hr : Sys.Reachable s) :
    s.reserve = s.start + s.feesIn - s.paidOutTotal ∧ 0 ≤ s.reserve :=
  ⟨(reachable_inv hr).2.eq, (reachable_inv hr).2.nonneg⟩

/-! ## Holder desks -/

/-- Tokens left the wallet and it now holds less than its tier: the desk closes, flat. -/
theorem holder_sold_closes (d : Desk) (m : Mkt) (h : Hold) (t u : Int)
    (hh : d.holder = some h) (ha : d.status = .active) (hs : judge h t u = .sold) :
    (d.watch m t u).status = .closed ∧ (d.watch m t u).szi = 0 := by
  have := finish_keeps d m .closed
  simp only [watch, hh, ha, hs]
  simp [this.2.1, this.2.2]

/-- The wallet kept its tokens and only the price fell: the desk is not closed, only paused. -/
theorem holder_price_fall_pauses (d : Desk) (m : Mkt) (h : Hold) (t u b : Int)
    (hh : d.holder = some h) (ha : d.status = .active) (hb : h.baseline = some b)
    (hkeep : b ≤ t) (hpos : 1 < t) (hlow : u < h.reqCents) :
    (d.watch m t u).status = .active ∧ (d.watch m t u).holdShort = true := by
  have hj : judge h t u = .short := by
    simp only [judge, hb]
    have h1 : ¬ t ≤ 1 := by omega
    have h2 : ¬ h.reqCents ≤ u := by omega
    have h3 : ¬ t + 1 < b := by omega
    simp [h1, h2, h3]
  simp [watch, hh, ha, hj]

/-- While paused, nothing new opens. -/
theorem holder_short_blocks_opening (d : Desk) (m : Mkt) (q : Int) (t : Nat)
    (hh : d.holder.isSome) (hs : d.holdShort = true) (hr : ¬ d.reduces q) :
    d.trade m q t = none := by
  unfold trade
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · simp [hh, hs, hr]

/-- ... but closing is always allowed. -/
theorem holder_can_close (d : Desk) (m : Mkt) (t : Nat) (ha : d.status = .active)
    (hz : d.szi ≠ 0) : (d.close m t).isSome := by
  simp [close, ha, hz]

end DeskProof
