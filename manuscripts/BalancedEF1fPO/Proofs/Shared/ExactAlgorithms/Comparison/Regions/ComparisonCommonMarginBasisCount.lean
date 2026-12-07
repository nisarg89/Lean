import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ComparisonCommonMarginRows
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.StandardFormBasisCount

/-!
# Fixed-agent candidate count for the FE comparison-face LP

The strict-margin feasibility oracle has one original coordinate for each
welfare weight, one for each unanchored potential, and one common margin:
exactly `2n` coordinates. Its exact boxed-basis scan therefore considers a
polynomial number of candidate bases in the item count when `n` is fixed.
This theorem counts candidates; it does not bound bit operations per basis.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The manuscript's common-margin LP has exactly `2n` original variables. -/
theorem card_comparisonMarginColumn {n : ℕ} (anchor : Fin n) :
    Fintype.card (ComparisonMarginColumn n anchor) = 2 * n := by
  classical
  rw [Fintype.card_sum, card_comparisonEquationColumn]
  simp only [Fintype.card_unit]
  have hn := anchor.isLt
  omega

/-- The exact full-basis scanner has a fixed-agent polynomial candidate count
for the comparison-margin LP. -/
theorem comparisonMarginBasis_candidateCount_le (n m : ℕ) (anchor : Fin n) :
    (standardBasisCandidateList
      (Fintype.card (ComparisonMarginRow n m) +
        Fintype.card (ComparisonMarginColumn n anchor))
      (Fintype.card (ComparisonMarginColumn n anchor) +
        (Fintype.card (ComparisonMarginRow n m) +
          Fintype.card (ComparisonMarginColumn n anchor)))).length ≤
      (Fintype.card (ComparisonMarginRow n m) + 2 * n + 1) ^ (2 * n) := by
  rw [card_comparisonMarginColumn]
  exact boxedWeakBasis_candidateCount_le _ _

end FairDivision.FE
