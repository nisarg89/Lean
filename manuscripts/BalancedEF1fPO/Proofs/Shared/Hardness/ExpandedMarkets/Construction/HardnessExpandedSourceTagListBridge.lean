import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedSourceTagArray
import ArithmeticPrograms.Rational.RationalTableReconstruction
import Mathlib.Tactic

/-!
# Row-major source tags from the public valuation table

The rational-entry parser and the expanded-market category producer use
the same finite-product row-major index. This bridge converts the
parser's rational list to the exact source-tag array, pointwise.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Pointwise category projection commutes with the public table's
row-major `List.ofFn` layout. -/
theorem rationalSourceTagArray_eq_map
    {n : ℕ} (u : Fin n → Fin n → ℚ) :
    rationalSourceTagArray u =
      (FairDivision.FE.rationalTableEntries u).map
        expandedEntryCategory := by
  rw [FairDivision.FE.rationalTableEntries_eq_ofFn]
  unfold rationalSourceTagArray sourceTagArrayWords
  simp only [List.map_ofFn, Function.comp_def]

/-- The tag at a physical source cell is the classification of the
corresponding decoded rational entry. -/
theorem rationalSourceTagArray_get
    {n : ℕ} (u : Fin n → Fin n → ℚ)
    (i h : Fin n) :
    (rationalSourceTagArray u)[(sourceTagCellOffset i h).val]'(by
          simpa [rationalSourceTagArray_length] using
            (sourceTagCellOffset i h).isLt) =
      expandedEntryCategory (u i h) := by
  exact sourceTagArrayWords_get
    (fun i h => expandedEntryCategory (u i h)) i h

end FairDivision.FE.Hardness
