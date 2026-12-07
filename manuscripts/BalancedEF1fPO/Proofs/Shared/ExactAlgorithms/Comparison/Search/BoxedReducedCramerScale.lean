import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Basis.BoxedReducedIntegerDetBits

/-!
# Common scaling of reduced Cramer systems

A single nonzero common denominator may be cleared from every matrix entry
and right-hand-side coordinate without changing any Cramer quotient. This
is the algebraic step needed to apply the integer determinant-size lemmas to
the actual rational comparison-prefix candidate.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Simultaneously scaling all rows of a finite rational square system and
its right-hand side leaves each executable Cramer coordinate unchanged. -/
theorem finiteRationalCramerCandidate_smul
    {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℚ) (b : I → ℚ) (i : I)
    (d : ℚ) (hd : d ≠ 0) :
    finiteRationalCramerCandidate (d • M) (d • b) i =
      finiteRationalCramerCandidate M b i := by
  have hup : (d • M).updateCol i (d • b) =
      d • (M.updateCol i b) := by
    ext u v
    simp [Matrix.updateCol_apply, Matrix.smul_apply, Pi.smul_apply]
  simp only [finiteRationalCramerCandidate, Matrix.cramer_apply, hup,
    Matrix.det_smul]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hd)

end FairDivision.FE
