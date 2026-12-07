import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonRankPattern
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.GenericValuationField

/-!
# Rank transport from independent valuations to rational perturbations

The generic comparison matrix is first embedded in the rational-function
field.  This embedding preserves exactly which determinant minors vanish.
A rational valuation table realizing the same polynomial minor pattern
therefore has all the same selected row/column ranks.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The rational-function determinant of a generic comparison minor is
nonzero exactly when its defining polynomial is nonzero. -/
theorem generic_comparison_field_minor_ne_zero_iff
    {n m k : ℕ} (anchor : Fin n)
    (rows : Fin k → ComparisonEquationRow n m)
    (cols : Fin k → ComparisonEquationColumn n anchor) :
    ((comparisonEquationMatrix
      (fun i g => genericValuation (i, g)) anchor).submatrix rows cols).det ≠ 0 ↔
      ((genericComparisonEquationMatrix n m anchor).submatrix rows cols).det ≠ 0 := by
  let R := MvPolynomial (Fin n × Fin m) ℚ
  let K := GenericValuationField (Fin n × Fin m)
  let f : R →+* K := algebraMap R K
  have hmap : (genericComparisonEquationMatrix n m anchor).map f =
      comparisonEquationMatrix (fun i g => genericValuation (i, g)) anchor := by
    change (comparisonEquationMatrix
      (fun i g => MvPolynomial.X (i, g)) anchor).map f = _
    rw [comparisonEquationMatrix_map]
    rfl
  have hdet : f
      (((genericComparisonEquationMatrix n m anchor).submatrix rows cols).det) =
        ((comparisonEquationMatrix
          (fun i g => genericValuation (i, g)) anchor).submatrix rows cols).det := by
    rw [RingHom.map_det]
    change (((genericComparisonEquationMatrix n m anchor).submatrix rows cols).map f).det = _
    rw [← Matrix.submatrix_map, hmap]
  have hf : Function.Injective f := IsFractionRing.injective R K
  rw [← hdet]
  constructor
  · intro h hzero
    exact h (by rw [hzero]; simp)
  · intro h hzero
    exact h (hf (by simpa using hzero))

/-- Any rational table preserving the generic comparison-minor pattern has
exactly the generic rational-function rank after arbitrary row and column
selection. In particular, the column selector may delete a welfare weight. -/
theorem generic_comparison_rank_submatrix_eq_rational
    {n m : ℕ} (anchor : Fin n)
    (v : Fin n → Fin m → ℚ)
    (hv : RealizesGenericComparisonMinorPattern anchor v)
    {a b : Type*} [Fintype a] [Fintype b]
    (rows : a → ComparisonEquationRow n m)
    (cols : b → ComparisonEquationColumn n anchor) :
    ((comparisonEquationMatrix
      (fun i g => genericValuation (i, g)) anchor).submatrix rows cols).rank =
      ((comparisonEquationMatrix v anchor).submatrix rows cols).rank := by
  classical
  apply rank_submatrix_eq_of_all_minors_nonzero_iff_cross_field
  intro k r c
  exact (generic_comparison_field_minor_ne_zero_iff anchor r c).trans
    (hv k r c).symm

end FairDivision.FE
