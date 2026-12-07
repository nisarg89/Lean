import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ComparisonEquationMatrix
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Evaluating comparison-matrix rows

This identifies the matrix-vector equation with the manuscript's scalar
pairwise tightness equation.  The potential at `anchor` is represented by
zero, since that column is omitted from the matrix.
-/

set_option autoImplicit false

namespace FairDivision.FE

open scoped Matrix

/-- Read the anchored potential coordinates from a comparison parameter
vector, inserting zero at the omitted anchor. -/
def comparisonPotential {n : ℕ} {K : Type*} [Zero K]
    (anchor : Fin n)
    (z : ComparisonEquationColumn n anchor → K) (i : Fin n) : K :=
  if hi : i = anchor then 0 else z (Sum.inr ⟨i, hi⟩)

/-- Sum of one selected potential coordinate over the omitted-anchor
column type. -/
private theorem sum_comparisonPotential_coordinate
    {n : ℕ} {K : Type*} [AddCommMonoid K]
    (anchor : Fin n)
    (z : ComparisonEquationColumn n anchor → K) (i : Fin n) :
    (∑ a : {j : Fin n // j ≠ anchor},
      if a.1 = i then z (Sum.inr a) else 0) =
        comparisonPotential anchor z i := by
  classical
  by_cases hi : i = anchor
  · subst i
    simp only [comparisonPotential, dif_pos rfl]
    apply Finset.sum_eq_zero
    intro a _
    simp [a.2]
  · let b : {j : Fin n // j ≠ anchor} := ⟨i, hi⟩
    have heq : ∀ a : {j : Fin n // j ≠ anchor},
        (a.1 = i) ↔ a = b := by
      intro a
      constructor
      · intro h
        exact Subtype.ext h
      · intro h
        exact congrArg Subtype.val h
    simp_rw [heq]
    simpa [comparisonPotential, hi, b] using
      (Fintype.sum_ite_eq' b (fun a : {j : Fin n // j ≠ anchor} =>
        z (Sum.inr a)))

/-- Applying the comparison matrix to a parameter vector gives the
pairwise equation in the manuscript. -/
theorem comparisonEquationMatrix_mulVec_apply
    {n m : ℕ} {K : Type*} [Field K]
    (v : Fin n → Fin m → K) (anchor : Fin n)
    (z : ComparisonEquationColumn n anchor → K)
    (row : ComparisonEquationRow n m) :
    (comparisonEquationMatrix v anchor *ᵥ z) row =
      z (Sum.inl row.2.1.1) * v row.2.1.1 row.1 -
        z (Sum.inl row.2.1.2) * v row.2.1.2 row.1 -
          comparisonPotential anchor z row.2.1.1 +
            comparisonPotential anchor z row.2.1.2 := by
  classical
  let g := row.1
  let i := row.2.1.1
  let j := row.2.1.2
  have hw (a : Fin n) :
      (∑ t : Fin n, (if t = a then v a g else 0) * z (Sum.inl t)) =
        v a g * z (Sum.inl a) := by
    simp [ite_mul]
  have hp (a : Fin n) :
      (∑ t : {u : Fin n // u ≠ anchor},
        (if t.1 = a then (1 : K) else 0) * z (Sum.inr t)) =
        comparisonPotential anchor z a := by
    simpa only [ite_mul, one_mul, zero_mul] using
      sum_comparisonPotential_coordinate anchor z a
  simp only [Matrix.mulVec_apply_eq_sum, Fintype.sum_sum_type,
    comparisonEquationMatrix, sub_mul, Finset.sum_sub_distrib]
  rw [hw i, hw j, hp j, hp i]
  ring

end FairDivision.FE
