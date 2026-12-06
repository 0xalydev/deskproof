/-
  DeskProof.Lemmas — what each desk operation leaves alone.
-/
import DeskProof.System

namespace DeskProof
namespace Desk

/-- The fields no operation may change: identity, lineage, plan, phase, starting capital. -/
def Frame (d d' : Desk) : Prop :=
  d'.id = d.id ∧ d'.parent = d.parent ∧ d'.plan = d.plan ∧ d'.phase = d.phase ∧
  d'.initial = d.initial

/-- Frame, plus nothing about payouts changes. -/
def Keeps (d d' : Desk) : Prop :=
  d.Frame d' ∧ d'.pending = d.pending ∧ d'.paidOut = d.paidOut ∧ d'.payouts = d.payouts

theorem Frame.refl (d : Desk) : d.Frame d := by simp [Frame]

theorem Frame.trans {a b c : Desk} (h1 : a.Frame b) (h2 : b.Frame c) : a.Frame c := by
  unfold Frame at *
  obtain ⟨_, _, _, _, _⟩ := h1
  obtain ⟨_, _, _, _, _⟩ := h2
  simp_all

theorem Frame.totalX {a b : Desk} (h : a.Frame b) : b.totalX = a.totalX := by
  obtain ⟨_, _, hp, _, hi⟩ := h
  simp [Desk.totalX, hp, hi]

theorem Keeps.refl (d : Desk) : d.Keeps d := by simp [Keeps, Frame]

theorem Keeps.trans {a b c : Desk} (h1 : a.Keeps b) (h2 : b.Keeps c) : a.Keeps c := by
  unfold Keeps Frame at *
  obtain ⟨⟨_, _, _, _, _⟩, _, _, _⟩ := h1
  obtain ⟨⟨_, _, _, _, _⟩, _, _, _⟩ := h2
  simp_all

theorem fill_keeps (d : Desk) (m : Mkt) (q : Int) (t : Nat) :
    d.Keeps (d.fill m q t) ∧ (d.fill m q t).status = d.status := by
  unfold fill
  repeat' split
  all_goals simp [Keeps, Frame]

theorem trade_spec {d d' : Desk} {m : Mkt} {q : Int} {t : Nat} (h : d.trade m q t = some d') :
    d.status = .active ∧ d' = d.fill m q t := by
  unfold trade at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · rename_i hs _ _ _ _
            simp at h
            exact ⟨by simpa using hs, h.symm⟩

theorem close_spec {d d' : Desk} {m : Mkt} {t : Nat} (h : d.close m t = some d') :
    d.status = .active ∧ d' = d.fill m (-d.szi) t := by
  unfold close at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · rename_i hs _
      simp at h
      exact ⟨by simpa using hs, h.symm⟩

theorem fundHours_keeps (m : Mkt) : ∀ (n : Nat) (d : Desk),
    d.Keeps (fundHours m n d) ∧ (fundHours m n d).status = d.status
  | 0, d => ⟨Keeps.refl d, rfl⟩
  | n + 1, d => by
    have ih := fundHours_keeps m n (d.fundHour m)
    have h1 : d.Keeps (d.fundHour m) := by simp [Keeps, Frame, fundHour]
    refine ⟨Keeps.trans h1 ih.1, ?_⟩
    simp only [fundHours]
    rw [ih.2]; rfl

theorem newDay_keeps (d : Desk) (m : Mkt) :
    d.Keeps (d.newDay m) ∧ (d.newDay m).status = d.status := by
  unfold newDay
  split
  · exact ⟨Keeps.refl d, rfl⟩
  · have h := fundHours_keeps m 24 d
    unfold Keeps Frame at *
    obtain ⟨⟨_, _, _, _, _⟩, _, _, _⟩ := h.1
    simp_all

theorem flatten_keeps (d : Desk) (m : Mkt) :
    d.Keeps (d.flatten m) ∧ (d.flatten m).status = d.status ∧ (d.flatten m).szi = 0 := by
  unfold flatten
  split
  · rename_i h; exact ⟨Keeps.refl d, rfl, h⟩
  · simp [Keeps, Frame]

theorem finish_keeps (d : Desk) (m : Mkt) (s : Status) :
    d.Keeps (d.finish m s) ∧ (d.finish m s).status = s ∧ (d.finish m s).szi = 0 := by
  have h := flatten_keeps d m
  unfold finish
  unfold Keeps Frame at *
  obtain ⟨⟨_, _, _, _, _⟩, _, _, _⟩ := h.1
  simp_all

theorem watch_keeps (d : Desk) (m : Mkt) (t u : Int) :
    d.Keeps (d.watch m t u) ∧
    ((d.watch m t u).status = d.status ∨ (d.watch m t u).status = .closed) := by
  unfold watch
  split
  · exact ⟨Keeps.refl d, Or.inl rfl⟩
  · split
    · exact ⟨Keeps.refl d, Or.inl rfl⟩
    · split
      · have h := finish_keeps d m .closed
        exact ⟨h.1, Or.inr h.2.1⟩
      · simp [Keeps, Frame]
      · simp [Keeps, Frame]

/-- Ended desks ignore holding readings. -/
theorem watch_ended (d : Desk) (m : Mkt) (t u : Int) (h : d.status ≠ .active) :
    d.watch m t u = d := by
  unfold watch
  split
  · rfl
  · simp [h]

theorem request_spec {d d' : Desk} {m : Mkt} {t : Nat} {po : Payout}
    (h : d.request m t = some (d', po)) :
    d.phase = .funded ∧ d.status = .active ∧ d.szi = 0 ∧ d.pending = none ∧ d.waitOk t ∧
    d.minClaim ≤ d.balance - d.initial ∧ d.floorX < d.equity m * 10000 ∧
    po = d.payoutOf (d.balance - d.initial) ∧
    d' = { d with balance := d.balance - po.reserved, dayFlow := d.dayFlow - po.reserved,
                  pending := some po } := by
  unfold request at h
  split at h
  · simp at h
  · rename_i h1
    split at h
    · simp at h
    · rename_i h2
      split at h
      · simp at h
      · rename_i h3
        split at h
        · simp at h
        · rename_i h4
          split at h
          · simp at h
          · rename_i h5
            split at h
            · simp at h
            · rename_i h6
              split at h
              · simp at h
              · rename_i h7
                simp at h
                obtain ⟨h8, h9⟩ := h
                subst h9
                refine ⟨by simpa using h1, by simpa using h2, by simpa using h3, ?_, by simpa using h5,
                  by omega, by omega, rfl, h8.symm⟩
                cases hp : d.pending <;> simp_all

theorem request_frame {d d' : Desk} {m : Mkt} {t : Nat} {po : Payout}
    (h : d.request m t = some (d', po)) :
    d.Frame d' ∧ d'.status = d.status ∧ d'.paidOut = d.paidOut ∧ d'.payouts = d.payouts := by
  have := request_spec h
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := this
  simp [Frame]

theorem settle_frame (d : Desk) (t : Nat) :
    d.Frame (d.settle t) ∧ (d.settle t).status = d.status ∧ (d.settle t).szi = d.szi ∧
    (d.settle t).balance = d.balance := by
  unfold settle
  split <;> simp [Frame]

theorem settle_none (d : Desk) (t : Nat) (h : d.pending = none) : d.settle t = d := by
  unfold settle; simp [h]

end Desk

/-! ## Counting funded desks -/

/-- How many desks in the list were opened from desk `i`. -/
def kids : List Desk → Nat → Nat
  | [], _ => 0
  | d :: ds, i => (if d.parent = some i then 1 else 0) + kids ds i

theorem kids_append (a b : List Desk) (i : Nat) : kids (a ++ b) i = kids a i + kids b i := by
  induction a with
  | nil => simp [kids]
  | cons d ds ih => simp [kids, ih]; omega

theorem kids_single (d : Desk) (i : Nat) :
    kids [d] i = if d.parent = some i then 1 else 0 := by simp [kids]

theorem kids_zero (ds : List Desk) (n : Nat) (h : ∀ d ∈ ds, ∀ p, d.parent = some p → p < n) :
    kids ds n = 0 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [kids]
    have h1 : ¬ d.parent = some n := fun hp => by
      have := h d (by simp) n hp; omega
    simp only [h1, ite_false, Nat.zero_add]
    exact ih (fun d' hd' => h d' (by simp [hd']))

end DeskProof
