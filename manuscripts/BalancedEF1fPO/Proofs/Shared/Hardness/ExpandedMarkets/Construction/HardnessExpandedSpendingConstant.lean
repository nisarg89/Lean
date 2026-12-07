import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedCounts
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessSourceSpendingConstantCore

/-!
# Sharp arithmetic for the recovered source budget

Keep the interpolation charge and positive-column shortfall separate
until the final step. This yields the manuscript's coefficient
`M(2n+1)(I+B)/k` without counting interpolation mass twice.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Combine the retained-row, selected-fill, and row-correction costs
with the exact interpolation population `I=n(2T-1)`. A source agent
index supplies the needed fact `n≥1`. -/
theorem expandedSource_spending_constant {n k T : ℕ}
    (i : Fin n) (M B D retained finalCost : ℝ)
    (hk : 0 < k) (hM : 0 ≤ M)
    (hD : (k : ℝ) * D ≤ B)
    (hretained : retained ≤
      ((k : ℝ) + ((2 * T - 1 : ℕ) : ℝ) * M) / k)
    (hfinal : finalCost ≤ retained + M * D +
      M * (2 * n * (((interpolationCount n T : ℝ) + B) / k))) :
    finalCost ≤ 1 + M * (2 * n + 1) *
      (((interpolationCount n T : ℝ) + B) / k) := by
  exact source_spending_constant (L := 2 * T - 1) i M B D retained finalCost
    hk hM hD hretained hfinal

end FairDivision.FE.Hardness
