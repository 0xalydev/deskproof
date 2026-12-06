/-
  DeskProof.Invariants — what holds in every reachable state.
-/
import DeskProof.Lemmas

namespace DeskProof
open Desk

/-! ## Tick verdicts -/

theorem verdict_breach {d : Desk} {m : Mkt} (h : d.verdict m = .breach) :
    d.status = .active ∧ d.equity m * 10000 ≤ d.floorX := by
  unfold verdict at h
  split at h
  · simp at h
  · split at h
    · rename_i h1 h2; exact ⟨by simpa using h1, h2⟩
    · split at h <;> simp at h

theorem verdict_pass {d : Desk} {m : Mkt} (h : d.verdict m = .pass) :
    d.status = .active ∧ d.floorX < d.equity m * 10000 ∧ d.phase = .eval ∧
    0 < d.plan.targetBps ∧ d.targetX ≤ (d.equity m - d.closeCost m) * 10000 := by
  unfold verdict at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · rename_i h1 h2 h3
        exact ⟨by simpa using h1, by omega, h3.1, h3.2.1, h3.2.2⟩
      · simp at h

theorem verdict_none {d : Desk} {m : Mkt} (h : d.verdict m = .none) (ha : d.status = .active) :
    d.floorX < d.equity m * 10000 := by
  unfold verdict at h
  split at h
  · rename_i h1; exact absurd ha h1
  · split at h
    · simp at h
    · rename_i h2; omega

theorem verdict_ended {d : Desk} {m : Mkt} (h : d.status ≠ .active) : d.verdict m = .none := by
  unfold verdict; simp [h]

/-! ## The lineage invariant -/

structure Lin (s : Sys) : Prop where
  ids : ∀ d ∈ s.done, d.id < s.cur.id
  curLt : s.cur.id < s.nextId
  parents : ∀ d ∈ s.all, ∀ p, d.parent = some p → p < s.nextId
  kidsOk : ∀ d ∈ s.all, kids s.all d.id = if d.phase = .eval ∧ d.status = .passed then 1 else 0
  notPassed : s.cur.status ≠ .passed
  evalClean : ∀ d ∈ s.all, d.phase = .eval → d.pending = none ∧ d.paidOut = 0 ∧ d.payouts = 0
  known : s.cur.plan.Known
  pos : 0 < s.cur.initial

/-- The reserve ledger. -/
structure Led (s : Sys) : Prop where
  eq : s.reserve = s.start + s.feesIn - s.paidOutTotal
  nonneg : 0 ≤ s.reserve

theorem mem_all {s : Sys} {d : Desk} : d ∈ s.all ↔ d ∈ s.done ∨ d = s.cur := by
  simp [Sys.all]

theorem kids_all_eq {s s' : Sys} (hd : s'.done = s.done) (hp : s'.cur.parent = s.cur.parent)
    (i : Nat) : kids s'.all i = kids s.all i := by
  simp [Sys.all, kids_append, kids_single, hd, hp]

/-- Replacing the current desk by one with the same frame keeps the invariant. -/
theorem Lin.update {s s' : Sys} (h : Lin s) (hd : s'.done = s.done) (hn : s'.nextId = s.nextId)
    (hf : s.cur.Frame s'.cur) (hp : s'.cur.status ≠ .passed)
    (he : s'.cur.phase = .eval → s'.cur.pending = none ∧ s'.cur.paidOut = 0 ∧ s'.cur.payouts = 0) :
    Lin s' := by
  obtain ⟨hid, hpar, hpl, hph, hin⟩ := hf
  have hk := kids_all_eq hd hpar
  constructor
  · intro d hdm; rw [hd] at hdm; rw [hid]; exact h.ids d hdm
  · rw [hid, hn]; exact h.curLt
  · intro d hdm p hpp
    rw [hn]
    rcases mem_all.mp hdm with hm | hm
    · rw [hd] at hm; exact h.parents d (mem_all.mpr (Or.inl hm)) p hpp
    · subst hm; rw [hpar] at hpp; exact h.parents s.cur (mem_all.mpr (Or.inr rfl)) p hpp
  · intro d hdm
    rw [hk]
    rcases mem_all.mp hdm with hm | hm
    · rw [hd] at hm; exact h.kidsOk d (mem_all.mpr (Or.inl hm))
    · subst hm
      rw [hid, h.kidsOk s.cur (mem_all.mpr (Or.inr rfl))]
      simp [h.notPassed, hp]
  · exact hp
  · intro d hdm hev
    rcases mem_all.mp hdm with hm | hm
    · rw [hd] at hm; exact h.evalClean d (mem_all.mpr (Or.inl hm)) hev
    · subst hm; exact he hev
  · rw [hpl]; exact h.known
  · rw [hin]; exact h.pos

/-! ## One step, in three stages -/

theorem gate_props (s : Sys) (q : Int) :
    s.cur.Keeps (s.gate q) ∧
    ((s.gate q).status = s.cur.status ∨ (s.gate q).status = .closed) ∧
    (s.cur.status ≠ .active → s.gate q = s.cur) := by
  unfold Sys.gate
  split
  · rename_i h
    exact ⟨(watch_keeps _ _ _ _).1, (watch_keeps _ _ _ _).2, fun hn => absurd h.2.1 hn⟩
  · exact ⟨Keeps.refl _, Or.inl rfl, fun _ => rfl⟩

/-- What the event stage changes. -/
theorem apply_props (s : Sys) (e : Ev) :
    (s.apply e).1.done = s.done ∧ (s.apply e).1.nextId = s.nextId ∧
    s.cur.Frame (s.apply e).1.cur ∧
    ((s.apply e).1.cur.status = s.cur.status ∨ (s.apply e).1.cur.status = .closed) ∧
    (s.cur.phase = .eval → (s.apply e).1.cur.pending = s.cur.pending ∧
      (s.apply e).1.cur.paidOut = s.cur.paidOut ∧ (s.apply e).1.cur.payouts = s.cur.payouts) ∧
    (s.apply e).1.reserve = s.reserve ∧ (s.apply e).1.start = s.start ∧
    (s.apply e).1.feesIn = s.feesIn ∧ (s.apply e).1.paidOutTotal = s.paidOutTotal ∧
    (s.cur.status ≠ .active → (s.apply e).1.cur = s.cur) := by
  cases e with
  | trade q =>
    obtain ⟨⟨gf, gp1, gp2, gp3⟩, gst, gend⟩ := gate_props s q
    simp only [Sys.apply]
    split
    · rename_i d hd
      obtain ⟨ha, rfl⟩ := trade_spec hd
      obtain ⟨⟨hf, hp1, hp2, hp3⟩, hst⟩ := fill_keeps (s.gate q) s.mkt q s.now
      refine ⟨?_, ?_, Frame.trans gf hf, ?_, fun _ => ⟨hp1.trans gp1, hp2.trans gp2, hp3.trans gp3⟩,
        ?_, ?_, ?_, ?_, ?_⟩ <;> try trivial
      · rw [hst]; exact gst
      · intro hn; rw [gend hn] at ha; exact absurd ha hn
    · refine ⟨?_, ?_, gf, gst, fun _ => ⟨gp1, gp2, gp3⟩, ?_, ?_, ?_, ?_, gend⟩ <;> trivial
  | close =>
    simp only [Sys.apply]
    split
    · rename_i d hd
      obtain ⟨ha, rfl⟩ := close_spec hd
      obtain ⟨⟨hf, hp1, hp2, hp3⟩, hst⟩ := fill_keeps s.cur s.mkt (-s.cur.szi) s.now
      refine ⟨?_, ?_, hf, Or.inl hst, fun _ => ⟨hp1, hp2, hp3⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> try trivial
      intro hn; exact absurd ha hn
    · simp [Frame.refl]
  | price p =>
    exact ⟨rfl, rfl, Frame.refl _, Or.inl rfl, fun _ => ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl,
      fun _ => rfl⟩
  | day =>
    simp only [Sys.apply]
    obtain ⟨⟨hf, hp1, hp2, hp3⟩, hst⟩ := newDay_keeps s.cur s.mkt
    refine ⟨?_, ?_, hf, Or.inl hst, fun _ => ⟨hp1, hp2, hp3⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> try trivial
    intro hn; simp [newDay, hn]
  | payout =>
    simp only [Sys.apply]
    split
    · rename_i d po hd
      have hs := request_spec hd
      obtain ⟨hf, hst, _, _⟩ := request_frame hd
      refine ⟨rfl, rfl, hf, Or.inl hst, ?_, rfl, rfl, rfl, rfl, ?_⟩
      · intro hev; rw [hs.1] at hev; cases hev
      · intro hn; exact absurd hs.2.1 hn
    · simp [Frame.refl]
  | hold t u =>
    simp only [Sys.apply]
    obtain ⟨⟨hf, hp1, hp2, hp3⟩, hst⟩ := watch_keeps s.cur s.mkt t u
    refine ⟨?_, ?_, hf, hst, fun _ => ⟨hp1, hp2, hp3⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> try trivial
    intro hn; exact watch_ended s.cur s.mkt t u hn

/-- What the payout processor changes. -/
theorem pay_props (s : Sys) :
    s.pay.done = s.done ∧ s.pay.nextId = s.nextId ∧ s.pay.mkt = s.mkt ∧
    s.cur.Frame s.pay.cur ∧ s.pay.cur.status = s.cur.status ∧ s.pay.cur.szi = s.cur.szi ∧
    (s.cur.pending = none → s.pay.cur = s.cur) ∧
    s.pay.start = s.start ∧ s.pay.feesIn = s.feesIn ∧
    s.pay.reserve = s.reserve - (s.pay.paidOutTotal - s.paidOutTotal) ∧
    (0 ≤ s.reserve → 0 ≤ s.pay.reserve) := by
  unfold Sys.pay
  split
  · rename_i hp
    exact ⟨rfl, rfl, rfl, Frame.refl _, rfl, rfl, fun _ => rfl, rfl, rfl, by omega, id⟩
  · rename_i po hp
    split
    · rename_i hle
      obtain ⟨hf, hst, hsz, _⟩ := settle_frame s.cur s.now
      refine ⟨rfl, rfl, rfl, hf, hst, hsz, ?_, rfl, rfl, by simp; omega, fun _ => by simp; omega⟩
      intro hn; rw [hp] at hn; cases hn
    · exact ⟨rfl, rfl, rfl, Frame.refl _, rfl, rfl, fun _ => rfl, rfl, rfl, by omega, id⟩

theorem child_fields (s : Sys) :
    s.child.id = s.nextId ∧ s.child.parent = some s.cur.id ∧ s.child.plan = s.cur.plan ∧
    s.child.phase = .funded ∧ s.child.status = .active ∧ s.child.initial = s.cur.initial ∧
    s.child.balance = s.cur.initial ∧ s.child.dayOpen = s.cur.initial ∧ s.child.dayFlow = 0 ∧
    s.child.szi = 0 ∧ s.child.cost = 0 ∧ s.child.pending = none ∧ s.child.paidOut = 0 := by
  simp [Sys.child, Desk.fresh]

theorem Lin.tick {s : Sys} (h : Lin s) : Lin s.tick := by
  unfold Sys.tick
  split
  · exact h
  · rename_i hv
    obtain ⟨⟨hf, hp1, hp2, hp3⟩, hst, _⟩ := finish_keeps s.cur s.mkt .breached
    refine h.update (s' := { s with cur := s.cur.finish s.mkt .breached }) rfl rfl hf
      (by show (s.cur.finish s.mkt .breached).status ≠ .passed; rw [hst]; simp) ?_
    intro hev
    have hev' : s.cur.phase = .eval := by rw [← hf.2.2.2.1]; exact hev
    have := h.evalClean s.cur (mem_all.mpr (Or.inr rfl)) hev'
    exact ⟨hp1 ▸ this.1, hp2 ▸ this.2.1, hp3 ▸ this.2.2⟩
  · rename_i hv
    obtain ⟨_, _, hev, _, _⟩ := verdict_pass hv
    obtain ⟨⟨⟨fid, fpar, fpl, fph, fin⟩, fp1, fp2, fp3⟩, fst, _⟩ := finish_keeps s.cur s.mkt .passed
    obtain ⟨cid, cpar, cpl, cph, cst, cin, _, _, _, _, _, cpe, cpo⟩ := child_fields s
    have hcur0 : kids s.all s.cur.id = 0 := by
      rw [h.kidsOk s.cur (mem_all.mpr (Or.inr rfl))]; simp [h.notPassed]
    have hcl := h.curLt
    -- kids in the new lineage = kids before, plus the new funded desk under the evaluation
    have hk : ∀ i, kids (s.done ++ [s.cur.finish s.mkt .passed] ++ [s.child]) i =
        kids s.all i + (if s.cur.id = i then 1 else 0) := by
      intro i
      simp only [Sys.all, kids_append, kids_single, fpar, cpar, Option.some.injEq]
    constructor
    · intro d hdm
      simp only [List.mem_append, List.mem_singleton] at hdm
      show d.id < s.child.id
      rw [cid]
      rcases hdm with hm | hm
      · have := h.ids d hm; omega
      · subst hm; rw [fid]; exact hcl
    · show s.child.id < s.nextId + 1
      rw [cid]; omega
    · intro d hdm p hpp
      show p < s.nextId + 1
      simp only [Sys.all, List.mem_append, List.mem_singleton] at hdm
      rcases hdm with (hm | hm) | hm
      · have := h.parents d (mem_all.mpr (Or.inl hm)) p hpp; omega
      · subst hm; rw [fpar] at hpp
        have := h.parents s.cur (mem_all.mpr (Or.inr rfl)) p hpp; omega
      · subst hm; rw [cpar] at hpp; cases hpp; omega
    · intro d hdm
      show kids (s.done ++ [s.cur.finish s.mkt .passed] ++ [s.child]) d.id = _
      rw [hk]
      simp only [Sys.all, List.mem_append, List.mem_singleton] at hdm
      rcases hdm with (hm | hm) | hm
      · have h1 := h.ids d hm
        have h2 : s.cur.id ≠ d.id := by omega
        simp only [h2, ite_false, Nat.add_zero]
        exact h.kidsOk d (mem_all.mpr (Or.inl hm))
      · subst hm
        rw [fid, hcur0]
        simp [fph, fst, hev]
      · subst hm
        rw [cid, kids_zero _ _ h.parents]
        have : s.cur.id ≠ s.nextId := by omega
        simp [this, cph]
    · show s.child.status ≠ .passed
      rw [cst]; simp
    · intro d hdm hdev
      simp only [Sys.all, List.mem_append, List.mem_singleton] at hdm
      rcases hdm with (hm | hm) | hm
      · exact h.evalClean d (mem_all.mpr (Or.inl hm)) hdev
      · subst hm
        have := h.evalClean s.cur (mem_all.mpr (Or.inr rfl)) hev
        exact ⟨fp1 ▸ this.1, fp2 ▸ this.2.1, fp3 ▸ this.2.2⟩
      · subst hm; rw [cph] at hdev; cases hdev
    · show s.child.plan.Known
      rw [cpl]; exact h.known
    · show 0 < s.child.initial
      rw [cin]; exact h.pos

theorem tick_ledger (s : Sys) :
    s.tick.reserve = s.reserve ∧ s.tick.start = s.start ∧ s.tick.feesIn = s.feesIn ∧
    s.tick.paidOutTotal = s.paidOutTotal := by
  unfold Sys.tick; split <;> simp

theorem Lin.step {s : Sys} (h : Lin s) (e : Ev) : Lin (s.step e) := by
  unfold Sys.step
  apply Lin.tick
  obtain ⟨ad, an, af, ast, aev, _⟩ := apply_props s e
  let s1 := (s.apply e).1
  have h1 : Lin s1 := by
    apply h.update ad an af
    · rcases ast with hs | hs
      · rw [hs]; exact h.notPassed
      · rw [hs]; simp
    · intro hev
      have hev' : s.cur.phase = .eval := by rw [← af.2.2.2.1]; exact hev
      have := h.evalClean s.cur (mem_all.mpr (Or.inr rfl)) hev'
      obtain ⟨q1, q2, q3⟩ := aev hev'
      exact ⟨q1 ▸ this.1, q2 ▸ this.2.1, q3 ▸ this.2.2⟩
  obtain ⟨pd, pn, _, pf, pst, _, pnone, _⟩ := pay_props s1
  apply h1.update pd pn pf
  · rw [pst]; exact h1.notPassed
  · intro hev
    have hev' : s1.cur.phase = .eval := by rw [← pf.2.2.2.1]; exact hev
    have := h1.evalClean s1.cur (mem_all.mpr (Or.inr rfl)) hev'
    rw [pnone this.1]; exact this

theorem Led.step {s : Sys} (h : Led s) (e : Ev) : Led (s.step e) := by
  unfold Sys.step
  obtain ⟨_, _, _, _, _, ar, as, af, ap, _⟩ := apply_props s e
  obtain ⟨_, _, _, _, _, _, _, ps, pf, pr, pnn⟩ := pay_props (s.apply e).1
  obtain ⟨tr, ts, tf, tp⟩ := tick_ledger (s.apply e).1.pay
  constructor
  · rw [tr, ts, tf, tp, pr, ps, pf, ar, as, af]
    have := h.eq; omega
  · rw [tr]; exact pnn (by rw [ar]; exact h.nonneg)

theorem tierFor_pos {u r z : Int} (h : tierFor u = some (r, z)) : 0 < z := by
  unfold tierFor at h
  split at h
  · simp at h; omega
  · split at h
    · simp at h; omega
    · split at h
      · simp at h; omega
      · simp at h

theorem fresh_lin (plan : Plan) (ph : Phase) (size : Int) (ho : Option Hold)
    (hk : plan.Known) (hs : 0 < size) (s : Sys) (hd : s.done = []) (hn : s.nextId = 1)
    (hc : s.cur = Desk.fresh 0 none plan ph size ho) : Lin s := by
  have hall : s.all = [Desk.fresh 0 none plan ph size ho] := by simp [Sys.all, hd, hc]
  constructor
  · intro d hdm; rw [hd] at hdm; cases hdm
  · rw [hc, hn]; simp [Desk.fresh]
  · intro d hdm p hpp
    rw [hall] at hdm; simp at hdm; subst hdm; simp [Desk.fresh] at hpp
  · intro d hdm
    rw [hall] at hdm ⊢; simp at hdm; subst hdm; simp [kids, Desk.fresh]
  · rw [hc]; simp [Desk.fresh]
  · intro d hdm _
    rw [hall] at hdm; simp at hdm; subst hdm; simp [Desk.fresh]
  · rw [hc]; simpa [Desk.fresh] using hk
  · rw [hc]; simpa [Desk.fresh] using hs

/-- Every reachable state satisfies both invariants. -/
theorem reachable_inv {s : Sys} (h : Sys.Reachable s) : Lin s ∧ Led s := by
  induction h with
  | buy plan size fee start m hk hs hf hst =>
    refine ⟨fresh_lin plan _ size none hk hs _ rfl rfl rfl, ?_, ?_⟩
    · simp [Sys.buy]
    · simp [Sys.buy]; omega
  | claim t u start m s hst hc =>
    unfold Sys.claimHolder at hc
    split at hc
    · simp at hc
    · rename_i req size htier
      simp at hc; subst hc
      refine ⟨fresh_lin .classic .eval size _ (by simp [Plan.Known]) (tierFor_pos htier) _
        rfl rfl rfl, ?_, ?_⟩
      · simp
      · simpa using hst
  | step s e _ ih => exact ⟨ih.1.step e, ih.2.step e⟩

end DeskProof
