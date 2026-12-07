import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLPDescriptor
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedSupportCorrectionLPPath
import Lax109476Proofs.RamMatrixVector
import Mathlib.Tactic

/-!
# Matrix-vector formulas for the two recovery LP budgets

The physical arithmetic reuses the exact matrix-vector and dot-product
programs.  A zero/one price mask selects positive-price columns; matrix
products give their retained masses and the ordinary row masses.  The
identities here identify those computed quantities with the precise
budgets in the structured column and correction LPs.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RecoveryBudgetMatrixForm

open RationalColumnFill RationalPathMove SourceColumnLP
open scoped BigOperators Matrix

/-- Rational indicator of a nonzero-price source good. -/
def priceMask {n : ℕ} (q : Fin n → ℚ) (g : Fin n) : ℚ :=
  if q g = 0 then 0 else 1

/-- The constant vector used by the imported sum and matrix primitives. -/
def ones (n : ℕ) : Fin n → ℚ := fun _ => 1

/-- Selected retained mass in one allocation row. -/
def selectedRowMass {n : ℕ}
    (Y : Fin n → Fin n → ℚ) (q : Fin n → ℚ)
    (i : Fin n) : ℚ :=
  ∑ g : Fin n, Y i g * priceMask q g

/-- Total selected-column indicator mass. -/
def maskTotal {n : ℕ} (q : Fin n → ℚ) : ℚ :=
  ∑ g : Fin n, priceMask q g

/-- Total retained mass in the selected columns. -/
def selectedMassTotal {n : ℕ}
    (Y : Fin n → Fin n → ℚ) (q : Fin n → ℚ) : ℚ :=
  ∑ i : Fin n, selectedRowMass Y q i

/-- The ordinary matrix-vector program computes selected mass rowwise. -/
theorem mulVec_priceMask {n : ℕ}
    (Y : Fin n → Fin n → ℚ) (q : Fin n → ℚ) :
    Y *ᵥ priceMask q = selectedRowMass Y q := by
  funext i
  rfl

/-- Multiplication by the ones vector gives exactly the row mass. -/
theorem mulVec_ones {n : ℕ}
    (Y : Fin n → Fin n → ℚ) (i : Fin n) :
    (Y *ᵥ ones n) i = ∑ g : Fin n, Y i g := by
  simp [Matrix.mulVec, dotProduct, ones]

/-- The selected deficit can be computed with two vector sums and one
rational subtraction; no column transpose is needed. -/
theorem selectedDeficit_eq_difference {n : ℕ}
    (Y : Fin n → Fin n → ℚ) (q : Fin n → ℚ) :
    selectedDeficit Y q = maskTotal q - selectedMassTotal Y q := by
  unfold selectedDeficit maskTotal selectedMassTotal selectedRowMass
  rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro g _
  by_cases hq : q g = 0
  · simp [priceMask, hq]
  · simp [priceMask, hq, columnShortfallRat]

/-- Rational summation by a dot product against the ones vector. -/
theorem dot_ones {n : ℕ} (v : Fin n → ℚ) :
    dotProduct v (ones n) = ∑ i : Fin n, v i := by
  simp [dotProduct, ones]

/-- The column LP budget is an ordinary row-surplus sum plus the
selected-deficit difference computed above. -/
theorem surplusBudget_eq_computed {n : ℕ}
    (Y : Fin n → Fin n → ℚ) (q : Fin n → ℚ) :
    surplusBudget Y q =
      (∑ i : Fin n, max ((Y *ᵥ ones n) i - 1) 0) +
        (maskTotal q - selectedMassTotal Y q) := by
  rw [surplusBudget, selectedDeficit_eq_difference]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [rowSurplusRat, mulVec_ones]

/-- The second LP's distance budget uses exactly the same computed
row-surplus sum, scaled by the integer `2n`. -/
theorem correctionBudget_eq_computed {n : ℕ}
    (Y : Fin n → Fin n → ℚ) :
    SupportCorrectionLP.correctionBudget Y =
      (2 * n : ℚ) *
        (∑ i : Fin n, max ((Y *ᵥ ones n) i - 1) 0) := by
  rw [SupportCorrectionLP.correctionBudget]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [rowSurplusRat, mulVec_ones]

end RecoveryBudgetMatrixForm
end FairDivision.FE.Hardness
