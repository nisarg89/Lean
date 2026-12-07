import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonMinorFamily
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.RankMinorConverse

/-!
# Rank transport from the FE generic comparison-minor pattern

The few-ties argument uses ranks of selected difference-equation rows, both
with all columns and with a welfare-weight column deleted. This theorem
packages the already proved rank-by-minors result for any two rational
valuation tables satisfying the same generic determinant pattern.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A rational valuation table realizes the generic nonzero-minor pattern. -/
def RealizesGenericComparisonMinorPattern {n m : ℕ}
    (anchor : Fin n) (v : Fin n → Fin m → ℚ) : Prop :=
  ∀ (k : ℕ) (rows : Fin k → ComparisonEquationRow n m)
    (cols : Fin k → ComparisonEquationColumn n anchor),
      ((comparisonEquationMatrix v anchor).submatrix rows cols).det ≠ 0 ↔
        ((genericComparisonEquationMatrix n m anchor).submatrix rows cols).det ≠ 0

/-- Two generic-pattern rational tables have the same ranks after any row
and column selection, including deletion of a weight column. -/
theorem comparison_rank_submatrix_eq_of_generic_pattern
    {n m : ℕ} (anchor : Fin n)
    (v w : Fin n → Fin m → ℚ)
    (hv : RealizesGenericComparisonMinorPattern anchor v)
    (hw : RealizesGenericComparisonMinorPattern anchor w)
    {a b : Type*} [Fintype a] [Fintype b]
    (rows : a → ComparisonEquationRow n m)
    (cols : b → ComparisonEquationColumn n anchor) :
    ((comparisonEquationMatrix v anchor).submatrix rows cols).rank =
      ((comparisonEquationMatrix w anchor).submatrix rows cols).rank := by
  classical
  apply rank_submatrix_eq_of_all_minors_nonzero_iff
  intro k r c
  exact (hv k r c).trans (hw k r c).symm

/-- The nearby rational table from `ComparisonMinorFamily` realizes the
generic pattern, and can therefore be used for any later selected-row rank
comparison. -/
theorem exists_nearby_rational_generic_comparison_rank_pattern
    {n m : ℕ} (anchor : Fin n) (v : Fin n → Fin m → ℚ)
    (η : ℚ) (hη : 0 < η) :
    ∃ w : Fin n → Fin m → ℚ,
      (∀ i g, |w i g - v i g| ≤ η) ∧
      RealizesGenericComparisonMinorPattern anchor w := by
  obtain ⟨w, hnear, hpattern⟩ :=
    exists_nearby_rational_comparison_minor_pattern anchor
      (fun ig => v ig.1 ig.2) η hη
  refine ⟨fun i g => w (i, g), ?_, ?_⟩
  · intro i g
    exact hnear (i, g)
  · exact hpattern

end FairDivision.FE
