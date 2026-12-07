import Lax109476Proofs.RationalArithmeticBounds
import Mathlib.Data.Finset.Fold
import Mathlib.Tactic

/-!
# Zero-initialized rational maximum prefixes

Mathlib supplies the finite maximum fold, insertion rule, and order
characterization. This adapter gives the physical index-prefix form
used by rational maximum loops and records that selecting a maximum
does not enlarge the reduced rational height.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.RationalMaximumPrefix

open Lax109476Proofs.RationalArithmeticBounds

def value {N : ℕ} (v : Fin N → ℚ) (k : ℕ) : ℚ :=
  (Finset.univ.filter (fun i : Fin N => i.val < k)).fold max 0 v

@[simp] theorem zero {N : ℕ} (v : Fin N → ℚ) : value v 0 = 0 := by
  simp [value]

theorem succ {N : ℕ} (v : Fin N → ℚ) (k : ℕ) (hk : k < N) :
    value v (k + 1) = max (value v k) (v ⟨k, hk⟩) := by
  have hSet :
      Finset.univ.filter (fun i : Fin N => i.val < k + 1) =
        insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin N => i.val < k)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert]
    constructor
    · intro hi
      by_cases h : i.val < k
      · exact Or.inr h
      · left
        apply Fin.ext
        simp
        omega
    · rintro (rfl | hi)
      · exact Nat.lt_succ_self k
      · omega
  unfold value
  rw [hSet, Finset.fold_insert (by simp)]
  exact max_comm _ _

/-- Zero plus a full finite maximum, with no nonempty-loop exception. -/
theorem done {N : ℕ} (hN : 0 < N) (v : Fin N → ℚ) :
    value v N = max 0 (Finset.univ.sup'
      (⟨⟨0, hN⟩, Finset.mem_univ _⟩ :
        (Finset.univ : Finset (Fin N)).Nonempty) v) := by
  have hAll : Finset.univ.filter (fun i : Fin N => i.val < N) =
      (Finset.univ : Finset (Fin N)) := by ext i; simp
  unfold value
  rw [hAll]
  apply le_antisymm
  · apply (Finset.fold_max_le _).mpr
    refine ⟨le_max_left _ _, ?_⟩
    intro i hi
    exact (Finset.le_sup' v hi).trans (le_max_right _ _)
  · apply max_le
    · exact (Finset.le_fold_max _).mpr (Or.inl le_rfl)
    · apply Finset.sup'_le
      intro i _
      exact (Finset.le_fold_max _).mpr (Or.inr ⟨i, Finset.mem_univ _, le_rfl⟩)

/-- Maximum selection preserves a common canonical numerator/denominator cap. -/
theorem height {N H : ℕ} (v : Fin N → ℚ) (k : ℕ)
    (hH : 1 ≤ H) (hv : ∀ i, Height (v i) H) :
    Height (value v k) H := by
  have hZero : Height (0 : ℚ) H := height_mono _ height_zero hH
  have hFold (s : Finset (Fin N)) : Height (s.fold max 0 v) H := by
    induction s using Finset.induction_on with
    | empty => simpa using hZero
    | @insert i s hi ih =>
        rw [Finset.fold_insert hi]
        rcases le_total (v i) (s.fold max 0 v) with h | h
        · rw [max_eq_right h]
          exact ih
        · rw [max_eq_left h]
          exact hv i
  exact hFold _

/-- A full prefix attains a largest coordinate whenever one is nonnegative. -/
theorem done_of_nonneg {N : ℕ} (hN : 0 < N) (v : Fin N → ℚ)
    (hv : ∀ i, 0 ≤ v i) :
    value v N = Finset.univ.sup'
      (⟨⟨0, hN⟩, Finset.mem_univ _⟩ :
        (Finset.univ : Finset (Fin N)).Nonempty) v := by
  rw [done hN v]
  apply max_eq_right
  exact (hv ⟨0, hN⟩).trans (Finset.le_sup' v (Finset.mem_univ _))

end FairDivision.Optimization.RationalMaximumPrefix
