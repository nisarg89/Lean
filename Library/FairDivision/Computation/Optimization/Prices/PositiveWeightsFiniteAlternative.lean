import EconCSLib.Math.LinearAlgebra.FourierMotzkin
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Real.Basic

/-!
# Positive supporting weights from a finite theorem of alternatives

The FE manuscript separates a finitely generated cone from the positive
simplex. This module first proves the equivalent finite linear alternative:
if no nonnegative conic combination of the directions is a nonzero
nonnegative vector, then one strictly positive functional is nonpositive on
all directions. A later module applies this to vertices of a polytope.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

open EconCSLib.LinearAlgebra

/-- The finite weak-inequality system for a positive supporting functional.
The coordinate rows require every weight to be at least one; the direction
rows require a nonpositive weighted directional value. -/
def positiveWeightAlternativeA {n : ℕ} {J : Type*} [Fintype J]
    (d : J → Fin n → ℝ) : (Fin n ⊕ J) → Fin n → ℝ
  | .inl i, k => if k = i then 1 else 0
  | .inr j, k => -d j k

/-- Right-hand sides of the positive supporting functional system. -/
def positiveWeightAlternativeB {n : ℕ} {J : Type*} [Fintype J] :
    (Fin n ⊕ J) → ℝ
  | .inl _ => 1
  | .inr _ => 0

/-- A certificate of infeasibility would be a nonzero nonnegative conic
combination of the input directions. -/
theorem positiveWeightAlternative_certificate_conic
    {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (d : J → Fin n → ℝ)
    (u : Fin n ⊕ J → ℝ)
    (hu : IsCertificate (positiveWeightAlternativeA d)
      positiveWeightAlternativeB u) :
    (∀ j, 0 ≤ u (.inr j)) ∧
    (∀ i, 0 ≤ ∑ j : J, u (.inr j) * d j i) ∧
    0 < ∑ i : Fin n, ∑ j : J, u (.inr j) * d j i := by
  classical
  rcases hu with ⟨hnonneg, hzero, hpositive⟩
  have hcolumn (i : Fin n) :
      u (.inl i) = ∑ j : J, u (.inr j) * d j i := by
    have hi := hzero i
    simp only [positiveWeightAlternativeA, Fintype.sum_sum_type] at hi
    simp [mul_ite, eq_comm, Finset.sum_neg_distrib] at hi
    linarith
  have hpositive' : 0 < ∑ i : Fin n, u (.inl i) := by
    simpa [positiveWeightAlternativeB, Fintype.sum_sum_type] using hpositive
  refine ⟨(fun j => hnonneg (.inr j)), ?_, ?_⟩
  · intro i
    rw [← hcolumn i]
    exact hnonneg (.inl i)
  · simpa only [← hcolumn] using hpositive'

/-- Finite Farkas formulation of the manuscript's positive-weight separation
step. The premise rules out a nonzero nonnegative conic combination of the
listed directions; the conclusion gives strictly positive supporting weights
for all of them. -/
theorem exists_positive_weights_of_no_nonnegative_conic_direction
    {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (d : J → Fin n → ℝ)
    (hno : ∀ coeff : J → ℝ,
      (∀ j, 0 ≤ coeff j) →
      (∀ i, 0 ≤ ∑ j : J, coeff j * d j i) →
      (∑ i : Fin n, ∑ j : J, coeff j * d j i) ≤ 0) :
    ∃ α : Fin n → ℝ,
      (∀ i, 0 < α i) ∧
      ∀ j, ∑ i : Fin n, α i * d j i ≤ 0 := by
  classical
  let A := positiveWeightAlternativeA d
  let b : Fin n ⊕ J → ℝ := positiveWeightAlternativeB
  have hncert : ¬ HasCertificate A b := by
    rintro ⟨u, hu⟩
    obtain ⟨hcoeff, hs, hstrict⟩ :=
      positiveWeightAlternative_certificate_conic d u hu
    have hbound := hno (fun j => u (.inr j)) hcoeff hs
    exact (not_lt_of_ge hbound) hstrict
  have hfeasible : IsFeasible A b := by
    by_contra h
    exact hncert ((theorem_of_alternative A b).mp h)
  obtain ⟨α, hα⟩ := hfeasible
  refine ⟨α, ?_, ?_⟩
  · intro i
    have hi := hα (.inl i)
    have hle : (1 : ℝ) ≤ α i := by
      simpa [rowEval, A, b, positiveWeightAlternativeA,
        positiveWeightAlternativeB] using hi
    linarith
  · intro j
    have hj := hα (.inr j)
    have hle : (0 : ℝ) ≤
        ∑ i : Fin n, (-d j i) * α i := by
      simpa [rowEval, A, b, positiveWeightAlternativeA,
        positiveWeightAlternativeB] using hj
    have hsum :
        (∑ i : Fin n, (-d j i) * α i) =
          -(∑ i : Fin n, α i * d j i) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsum] at hle
    linarith

end FairDivision.Optimization
