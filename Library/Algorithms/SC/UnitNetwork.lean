import Mathlib

/-! Unit capacities with a common integer denominator. A signed numerator
counts flow in multiples of 1/D. Edges are labelled, so parallel and
antiparallel edges remain distinct in a split network. -/
noncomputable section
namespace SantaClaus

structure UnitNetwork (V E : Type*) where
  src : E → V
  dst : E → V
  sink : V
  loopless : ∀ e, src e ≠ dst e
  terminal : ∀ e, src e ≠ sink

variable {V E : Type*} (N : UnitNetwork V E)

def UnitNetwork.touches (v : V) (e : E) : Prop := N.src e = v ∨ N.dst e = v

def UnitNetwork.traverses (v : V) (e : E) (u : V) : Prop :=
  (N.src e = v ∧ N.dst e = u) ∨ (N.dst e = v ∧ N.src e = u)

def UnitNetwork.fractional (D : ℤ) (x : E → ℤ) (e : E) : Prop := 0 < x e ∧ x e < D

variable [DecidableEq V]

def UnitNetwork.arrival (v : V) (e : E) : ℤ :=
  (if N.dst e = v then 1 else 0) - (if N.src e = v then 1 else 0)

def UnitNetwork.net [Fintype E] (x : E → ℤ) (v : V) : ℤ :=
  ∑ e, x e * N.arrival v e

def UnitNetwork.feasible [Fintype E] (D : ℤ) (b : V → ℤ) (x : E → ℤ) : Prop :=
  0 < D ∧ (∀ e, 0 ≤ x e ∧ x e ≤ D) ∧ ∀ v, N.net x v = D * b v

theorem UnitNetwork.next_fractional [Fintype E] {D : ℤ} {b : V → ℤ} {x : E → ℤ}
    (hx : N.feasible D b x) {v : V} {e : E} (he : UnitNetwork.fractional D x e)
    (hv : N.touches v e) :
    ∃ f : E, f ≠ e ∧ UnitNetwork.fractional D x f ∧ N.touches v f := by
  classical
  by_contra! h
  have hrest : D ∣ ∑ f ∈ Finset.univ.erase e, x f * N.arrival v f := by
    apply Finset.dvd_sum
    intro f hf
    by_cases htouch : N.touches v f
    · have hfrac : ¬ UnitNetwork.fractional D x f := fun h' =>
        h f (Finset.mem_erase.mp hf).1 h' htouch
      have hb := hx.2.1 f
      unfold UnitNetwork.fractional at hfrac
      rcases show x f = 0 ∨ x f = D by omega with h₀|hD
      · simp [h₀]
      · rw [hD]; exact dvd_mul_right _ _
    · unfold UnitNetwork.touches at htouch
      push Not at htouch
      simp [UnitNetwork.arrival, htouch]
  have hall : D ∣ N.net x v := by rw [hx.2.2 v]; exact dvd_mul_right _ _
  unfold UnitNetwork.net at hall
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e)] at hall
  have hterm : D ∣ x e * N.arrival v e := by
    simpa only [add_sub_cancel_left] using dvd_sub hall hrest
  have he' : D ∣ x e := by
    rcases hv with rfl|rfl
    · simpa [UnitNetwork.arrival, (N.loopless e).symm] using hterm
    · simpa [UnitNetwork.arrival, N.loopless e] using hterm
  exact he.2.not_ge (Int.le_of_dvd he.1 he')

omit [DecidableEq V] in
theorem first_collision [Fintype V] (v : ℕ → V) :
    ∃ i j, i < j ∧ j ≤ Fintype.card V ∧ v i = v j ∧
      ∀ k l, k < l → l < j → v k ≠ v l := by
  classical
  let m := Fintype.card V
  obtain ⟨a,b,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (m+1) => v i.val) (by simp [m])
  have hn : a.val ≠ b.val := fun h => hne (Fin.ext h)
  have hex : ∃ j, ∃ i < j, v i = v j := by
    rcases lt_or_gt_of_ne hn with h|h
    · exact ⟨_, _, h, he⟩
    · exact ⟨_, _, h, he.symm⟩
  obtain ⟨i, hi, hclose⟩ := Nat.find_spec hex
  refine ⟨i, Nat.find hex, hi, ?_, hclose, ?_⟩
  · rcases lt_or_gt_of_ne hn with h|h
    · exact (Nat.find_min' hex (m := b.val) ⟨_, h, he⟩).trans (Nat.le_of_lt_succ b.isLt)
    · exact (Nat.find_min' hex (m := a.val) ⟨_, h, he.symm⟩).trans (Nat.le_of_lt_succ a.isLt)
  · exact fun k l hkl hlj heq => Nat.find_min hex hlj ⟨k, hkl, heq⟩

end SantaClaus
