import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoverySelectedDeficitRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoverySurplusTotalRAM
import Mathlib.Tactic

/-!
# Explicit rational heights of the computed recovery budgets

These bounds are obtained from the imported dot-product height theorem
and the already proved exact rational sum/product bounds.  They depend
only on dimension and the input-coordinate height.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RecoveryBudgetHeight

open RecoveryBudgetMatrixForm
open Lax109476Proofs.RamDotProduct
open Lax109476Proofs.RamMatrixVector
open Lax109476Proofs.RationalArithmeticBounds
open scoped Matrix

/-- A reusable direct consequence of the imported dot-product height. -/
theorem vectorSum_height {n H : ℕ}
    (v : Fin n → ℚ) (hH : 1 ≤ H)
    (hv : ∀ i, Height (v i) H) :
    Height (∑ i : Fin n, v i) (cap n H) := by
  have h := prefix_height (List.ofFn v) (List.ofFn (ones n))
    n H n hH (by simp) (by simp) le_rfl
    (by intro q hq; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq; exact hv i)
    (by
      intro q hq
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
      exact height_nat 1 H hH hH)
  simpa [prefix_ofFn, ones] using h

def deficitHeight (n H : ℕ) : ℕ :=
  2 * RecoverySelectedDeficitRAM.totalHeight n H *
    RecoverySelectedDeficitRAM.totalHeight n H

def surplusHeight (n H : ℕ) : ℕ := cap n (2 * cap n H)

def budgetOperandHeight (n H : ℕ) : ℕ :=
  max (surplusHeight n H) (deficitHeight n H)

def columnBudgetHeight (n H : ℕ) : ℕ :=
  2 * budgetOperandHeight n H * budgetOperandHeight n H

theorem selectedDeficit_height {n H : ℕ}
    (Y : Fin n → Fin n → ℚ) (q : Fin n → ℚ)
    (hH : 1 ≤ H) (hY : ∀ i g, Height (Y i g) H) :
    Height (SourceColumnLP.selectedDeficit Y q) (deficitHeight n H) := by
  have hMaskH : ∀ g : Fin n, Height (priceMask q g) H := by
    intro g
    exact height_mono _ (RecoveryPriceMaskRAM.priceMask_height q g) hH
  have hRowH : 1 ≤ cap n H := hH.trans (cap_ge n H hH).2
  have hRows : ∀ i : Fin n, Height (selectedRowMass Y q i) (cap n H) := by
    intro i
    simpa [mulVec_priceMask] using
      mulVec_height n H Y (priceMask q) hH hY hMaskH i
  have hMaskTotal : Height (maskTotal q) (cap n 1) :=
    vectorSum_height (priceMask q) (by decide)
      (RecoveryPriceMaskRAM.priceMask_height q)
  have hSelectedTotal : Height (selectedMassTotal Y q) (cap n (cap n H)) :=
    vectorSum_height (selectedRowMass Y q) hRowH hRows
  have hMaskL := height_mono _ hMaskTotal
    (Nat.le_max_left (cap n 1) (cap n (cap n H)))
  have hSelectedL := height_mono _ hSelectedTotal
    (Nat.le_max_right (cap n 1) (cap n (cap n H)))
  rw [selectedDeficit_eq_difference]
  exact height_sub _ _ _ _ hMaskL hSelectedL

theorem surplusTotal_height {n H : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (hH : 1 ≤ H) (hY : ∀ i g, Height (Y i g) H) :
    Height (∑ i : Fin n, RationalColumnFill.rowSurplusRat Y i)
      (surplusHeight n H) := by
  have hMassH : 1 ≤ cap n H := hH.trans (cap_ge n H hH).2
  have hOnes : ∀ g : Fin n, Height (ones n g) H := by
    intro g
    exact height_nat 1 H hH hH
  have hMass := mulVec_height n H Y (ones n) hH hY hOnes
  have hSurplus : ∀ i : Fin n,
      Height (RationalColumnFill.rowSurplusRat Y i) (2 * cap n H) := by
    intro i
    simpa [RationalColumnFill.rowSurplusRat, mulVec_ones] using
      RecoveryRowSurplusRAM.rowSurplus_height
        ((Y *ᵥ ones n) i) (cap n H) hMassH (hMass i)
  exact vectorSum_height (RationalColumnFill.rowSurplusRat Y)
    (by omega) hSurplus

theorem columnBudget_height {n H : ℕ}
    (Y : Fin n → Fin n → ℚ) (q : Fin n → ℚ)
    (hH : 1 ≤ H) (hY : ∀ i g, Height (Y i g) H) :
    Height (SourceColumnLP.surplusBudget Y q) (columnBudgetHeight n H) := by
  have hS := height_mono _ (surplusTotal_height Y hH hY)
    (Nat.le_max_left (surplusHeight n H) (deficitHeight n H))
  have hD := height_mono _ (selectedDeficit_height Y q hH hY)
    (Nat.le_max_right (surplusHeight n H) (deficitHeight n H))
  exact height_add _ _ _ _ hS hD

end RecoveryBudgetHeight
end FairDivision.FE.Hardness
