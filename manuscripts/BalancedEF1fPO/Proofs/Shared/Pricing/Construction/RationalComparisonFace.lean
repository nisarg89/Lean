import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ComparisonFaceLinearization
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalSignWithWeakBounds

/-!
# Rational representatives of fixed-agent comparison faces

Every real comparison sign face meeting a rational weak-inequality region
has a rational representative in the same region. The theorem is stated
with generic weak rows so the normalized weight simplex, positive floor,
and anchored potential box can be supplied without another Farkas proof.
-/

set_option autoImplicit false

namespace FairDivision.FE

open scoped Matrix

/-- Interpret rational anchored matrix coordinates as real weights. -/
def realWeightsOfComparisonPoint {n : ℕ} (anchor : Fin n)
    (y : ComparisonEquationColumn n anchor → ℚ) : Fin n → ℝ :=
  fun i => (y (Sum.inl i) : ℝ)

/-- Interpret rational anchored matrix coordinates as real potentials. -/
def realPotentialsOfComparisonPoint {n : ℕ} (anchor : Fin n)
    (y : ComparisonEquationColumn n anchor → ℚ) : Fin n → ℝ :=
  fun i => ((comparisonPotential anchor y i : ℚ) : ℝ)

/-- Casting a rational matrix-row value yields the corresponding
adjusted-score difference. -/
theorem rationalComparisonRow_eval {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (anchor : Fin n)
    (y : ComparisonEquationColumn n anchor → ℚ)
    (row : ComparisonEquationRow n m) :
    ((∑ col : ComparisonEquationColumn n anchor,
      (comparisonEquationMatrix v anchor) row col * y col : ℚ) : ℝ) =
      (realWeightsOfComparisonPoint anchor y row.2.1.1 *
        (v row.2.1.1 row.1 : ℝ) -
        realPotentialsOfComparisonPoint anchor y row.2.1.1) -
      (realWeightsOfComparisonPoint anchor y row.2.1.2 *
        (v row.2.1.2 row.1 : ℝ) -
        realPotentialsOfComparisonPoint anchor y row.2.1.2) := by
  have h := comparisonEquationMatrix_mulVec_apply v anchor y row
  rw [Matrix.mulVec_apply_eq_sum] at h
  rw [h]
  push_cast
  dsimp [realWeightsOfComparisonPoint, realPotentialsOfComparisonPoint]
  ring

/-- A real point in a comparison face and a rational weak region has a
rational matrix point in the same face and weak region. -/
theorem exists_rational_comparison_face_in_weak_region
    {n m : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (v : Fin n → Fin m → ℚ) (anchor : Fin n)
    (B : J → ComparisonEquationColumn n anchor → ℚ) (d : J → ℚ)
    (α ξ : Fin n → ℝ)
    (hweak : ∀ j, (d j : ℝ) ≤
      ∑ col : ComparisonEquationColumn n anchor,
        (B j col : ℝ) * anchoredRealComparisonPoint anchor α ξ col) :
    ∃ y : ComparisonEquationColumn n anchor → ℚ,
      comparisonFaceSign v α ξ =
        comparisonFaceSign v
          (realWeightsOfComparisonPoint anchor y)
          (realPotentialsOfComparisonPoint anchor y) ∧
      (∀ j, d j ≤
        ∑ col : ComparisonEquationColumn n anchor, B j col * y col) := by
  classical
  let M := comparisonEquationMatrix v anchor
  obtain ⟨y, hsign, hbound⟩ :=
    exists_rational_sign_pattern_with_weak_bounds_finite
      M (comparisonFaceSign v α ξ) B d
      (anchoredRealComparisonPoint anchor α ξ)
      (holdsSign_comparisonEquationRow_real v anchor α ξ) hweak
  refine ⟨y, ?_, hbound⟩
  funext row
  have hrow := hsign row
  rw [rationalComparisonRow_eval] at hrow
  let a := realWeightsOfComparisonPoint anchor y row.2.1.1 *
      (v row.2.1.1 row.1 : ℝ) -
      realPotentialsOfComparisonPoint anchor y row.2.1.1
  let b := realWeightsOfComparisonPoint anchor y row.2.1.2 *
      (v row.2.1.2 row.1 : ℝ) -
      realPotentialsOfComparisonPoint anchor y row.2.1.2
  have hcomp := compare_eq_of_holdsSign_sub
    (comparisonFaceSign v α ξ row) a b hrow
  change comparisonFaceSign v
      (realWeightsOfComparisonPoint anchor y)
      (realPotentialsOfComparisonPoint anchor y) row =
        comparisonFaceSign v α ξ row at hcomp
  exact hcomp.symm

end FairDivision.FE
