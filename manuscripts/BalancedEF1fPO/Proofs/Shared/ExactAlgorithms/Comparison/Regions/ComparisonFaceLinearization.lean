import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ComparisonEquationEvaluation
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ComparisonFaceSupport
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalSignFeasibility

/-!
# Linear forms for the fixed-agent comparison faces

The anchored comparison matrix has the same row signs as the manuscript's
itemwise adjusted-score comparisons. This is the bridge from rational
linear feasibility to the recipient-support pattern on a face.
-/

set_option autoImplicit false

namespace FairDivision.FE

open scoped Matrix

/-- The real weight/potential vector in the anchored matrix coordinates. -/
def anchoredRealComparisonPoint {n : ℕ} (anchor : Fin n)
    (α ξ : Fin n → ℝ) : ComparisonEquationColumn n anchor → ℝ
  | .inl i => α i
  | .inr i => ξ i.1 - ξ anchor

theorem comparisonPotential_anchoredRealComparisonPoint {n : ℕ}
    (anchor : Fin n) (α ξ : Fin n → ℝ) (i : Fin n) :
    comparisonPotential anchor
      (anchoredRealComparisonPoint anchor α ξ) i =
      ξ i - ξ anchor := by
  by_cases hi : i = anchor
  · subst i
    simp [comparisonPotential, anchoredRealComparisonPoint]
  · simp [comparisonPotential, anchoredRealComparisonPoint, hi]

/-- A rational comparison row, evaluated at anchored real coordinates,
is exactly the difference of its two adjusted scores. -/
theorem comparisonEquationRow_real_eval {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (anchor : Fin n)
    (α ξ : Fin n → ℝ) (row : ComparisonEquationRow n m) :
    (∑ col : ComparisonEquationColumn n anchor,
      ((comparisonEquationMatrix v anchor) row col : ℝ) *
        anchoredRealComparisonPoint anchor α ξ col) =
      (α row.2.1.1 * (v row.2.1.1 row.1 : ℝ) - ξ row.2.1.1) -
        (α row.2.1.2 * (v row.2.1.2 row.1 : ℝ) - ξ row.2.1.2) := by
  classical
  let z := anchoredRealComparisonPoint anchor α ξ
  have hmap := comparisonEquationMatrix_map
    (Rat.castHom ℝ) v anchor
  have hrow := comparisonEquationMatrix_mulVec_apply
    (fun i g => (v i g : ℝ)) anchor z row
  calc
    _ = (((comparisonEquationMatrix v anchor).map (Rat.castHom ℝ)) *ᵥ z) row := by
      simp [Matrix.mulVec_apply_eq_sum, z]
    _ = (comparisonEquationMatrix (fun i g => (v i g : ℝ)) anchor *ᵥ z) row := by
      rw [hmap]
      simp
    _ = _ := by
      rw [hrow]
      rw [comparisonPotential_anchoredRealComparisonPoint,
        comparisonPotential_anchoredRealComparisonPoint]
      dsimp [z, anchoredRealComparisonPoint]
      ring

/-- The prescribed score-comparison sign is the sign of the corresponding
anchored rational matrix row at a real point. -/
theorem holdsSign_comparisonEquationRow_real {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (anchor : Fin n)
    (α ξ : Fin n → ℝ) (row : ComparisonEquationRow n m) :
    HoldsSign (comparisonFaceSign v α ξ row)
      (∑ col : ComparisonEquationColumn n anchor,
        ((comparisonEquationMatrix v anchor) row col : ℝ) *
          anchoredRealComparisonPoint anchor α ξ col) := by
  rw [comparisonEquationRow_real_eval]
  change HoldsSign
    (compare
      (α row.2.1.1 * (v row.2.1.1 row.1 : ℝ) - ξ row.2.1.1)
      (α row.2.1.2 * (v row.2.1.2 row.1 : ℝ) - ξ row.2.1.2))
    ((α row.2.1.1 * (v row.2.1.1 row.1 : ℝ) - ξ row.2.1.1) -
      (α row.2.1.2 * (v row.2.1.2 row.1 : ℝ) - ξ row.2.1.2))
  exact holdsSign_compare_sub _ _

end FairDivision.FE
