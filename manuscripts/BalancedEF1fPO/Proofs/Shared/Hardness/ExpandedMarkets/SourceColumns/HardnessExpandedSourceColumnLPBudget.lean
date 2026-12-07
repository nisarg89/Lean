import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLP
import Mathlib.Tactic

/-!
# Real interpretation of the source-column LP budgets

The rational LP uses the same selected-column deficit and total
row-surplus bounds as the paper's real recovery argument.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SourceColumnLP

open FairDivision.Finite
open RationalColumnFill
open RationalPathMove

/-- Exact cast of the positive-price column deficit. -/
theorem selectedDeficit_cast {n : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) :
    (selectedDeficit Y q : ℝ) =
      ∑ g ∈ Finset.univ.filter (fun g : Fin n => q g ≠ 0),
        columnShortfall
          (fun a h => (Y a h : ℝ)) g := by
  simp [selectedDeficit, Rat.cast_sum,
    columnShortfallRat_cast]

/-- Exact cast of the column-completion surplus budget. -/
theorem surplusBudget_cast {n : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) :
    (surplusBudget Y q : ℝ) =
      (∑ i : Fin n,
        rowSurplus
          (fun a g => (Y a g : ℝ)) i) +
      (∑ g ∈ Finset.univ.filter
          (fun g : Fin n => q g ≠ 0),
        columnShortfall
          (fun a h => (Y a h : ℝ)) g) := by
  simp [surplusBudget, selectedDeficit_cast,
    Rat.cast_sum, rowSurplusRat_cast]

end SourceColumnLP
end FairDivision.FE.Hardness
