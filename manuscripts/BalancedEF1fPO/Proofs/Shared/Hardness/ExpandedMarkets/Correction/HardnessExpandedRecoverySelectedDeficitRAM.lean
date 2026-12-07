import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryPriceMaskRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryMatrixVectorRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryVectorSumRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryDeficitDifferenceRAM
import Mathlib.Tactic

/-!
# Compute the actual selected-column deficit

The fixed pipeline multiplies the retained matrix by its computed
price mask, sums the resulting selected row masses, sums the mask,
and subtracts the two exact totals.  It uses the imported arithmetic
programs throughout and returns the precise manuscript deficit.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RecoverySelectedDeficitRAM

open RecoveryBudgetMatrixForm
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RamMatrixRows
open Lax109476Proofs.RamDotProduct
open Lax109476Proofs.RamMatrixVector
open Lax109476Proofs.RationalArithmeticBounds
open scoped Matrix

/-- Height sufficient for the two saved totals before subtraction. -/
def totalHeight (n H : ℕ) : ℕ :=
  max (cap n 1) (cap n (cap n H))

/-- Explicit numerical machine-word guards for this concrete pipeline. -/
structure WordBounds (n H B : ℕ) : Prop where
  dimensions : n + n + n * n + 1 < B
  matrix : 2 * (cap n H) ^ 2 + 3 < B
  selectedSum : 2 * (cap n (cap n H)) ^ 2 + 3 < B
  maskSum : 2 * (cap n 1) ^ 2 + 3 < B
  difference : 2 * (totalHeight n H) ^ 2 + 3 < B

/-- The arithmetic programs and their static workspace names. -/
def selectedDeficitRAM : Com :=
  .seq (RecoveryMatrixVectorRAM.applyRecoveryVector "fe.column.mask")
    (.seq (RecoveryVectorSumRAM.sumVector "ell.u" "fe.column.selected.total")
      (.seq (RecoveryVectorSumRAM.sumVector "fe.column.mask" "fe.column.mask.total")
        RecoveryDeficitDifferenceRAM.subtractTotals))

def vectorSumCost (n H : ℕ) : ℕ :=
  ((144 * (cap n H).size + 210 + 4) * n + 12) + 12

def selectedDeficitCost (n H : ℕ) : ℕ :=
  ((71 * n + 24) + (33 * n + 18 +
    (((4 + ((144 * (cap n H).size + 216 + 4) * n + 12) + 21 + 4) + 4) * n + 8))) +
    vectorSumCost n (cap n H) + vectorSumCost n 1 +
      (72 * (totalHeight n H).size + 118)

private theorem sum_height {n H : ℕ}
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

/-- The deficit is physically computed; neither a matching nor the
selected deficit itself is supplied to the initial state. -/
theorem selectedDeficitRAM_spec {n H : ℕ}
    (Y : Fin n → Fin n → ℚ) (q : Fin n → ℚ) (B : ℕ)
    (hH : 1 ≤ H) (hY : ∀ i g, Height (Y i g) H)
    (hWidth : WordBounds n H B) :
    Spec B
      (fun σ => MatrixRows "ell.shape" Y σ ∧
        Represents "fe.column.mask" (List.ofFn (priceMask q)) σ ∧
        Represents "fe.recovery.ones" (List.ofFn (ones n)) σ ∧
        (σ.arrs "ell.normal.s").length = n ∧
        (σ.arrs "ell.normal.n").length = n ∧
        (σ.arrs "ell.normal.d").length = n ∧
        (σ.arrs "ell.u.s").length = n ∧
        (σ.arrs "ell.u.n").length = n ∧
        (σ.arrs "ell.u.d").length = n ∧
        σ.vars "vec.n" = n)
      selectedDeficitRAM
      (fun _ τ => Value "fe.column.deficit" (SourceColumnLP.selectedDeficit Y q) τ ∧
        MatrixRows "ell.shape" Y τ ∧
        Represents "fe.column.mask" (List.ofFn (priceMask q)) τ ∧
        Represents "fe.recovery.ones" (List.ofFn (ones n)) τ ∧
        τ.vars "vec.n" = n)
      (selectedDeficitCost n H) := by
  have hnB : n < B := by have := hWidth.dimensions; omega
  have hRowH : 1 ≤ cap n H := hH.trans (cap_ge n H hH).2
  have hMask : ∀ g : Fin n, Height (priceMask q g) H := by
    intro g
    exact height_mono _ (RecoveryPriceMaskRAM.priceMask_height q g) hH
  have hSelectedRows : ∀ i : Fin n, Height (selectedRowMass Y q i) (cap n H) := by
    intro i
    simpa [mulVec_priceMask] using
      mulVec_height n H Y (priceMask q) hH hY hMask i
  have hMaskTotal : Height (maskTotal q) (cap n 1) := by
    exact sum_height (priceMask q) (by decide)
      (RecoveryPriceMaskRAM.priceMask_height q)
  have hSelectedTotal : Height (selectedMassTotal Y q) (cap n (cap n H)) := by
    exact sum_height (selectedRowMass Y q) hRowH hSelectedRows
  intro σ ⟨hMatrix, hMaskσ, hOnes, hNS, hNN, hND,
    hUS, hUN, hUD, hCount⟩
  obtain ⟨υ, hApply, hRows, _, hCountυ⟩ :=
    (RecoveryMatrixVectorRAM.applyRecoveryVector_spec
      Y (priceMask q) "fe.column.mask" B hH hY hMask
      hWidth.dimensions hWidth.matrix
      (by
        intro s hs t ht
        simp [Lax109476Proofs.RamCopy.suffixes] at hs ht
        rcases hs with rfl | rfl | rfl <;>
          rcases ht with rfl | rfl | rfl <;> decide))
      σ ⟨hMatrix, hMaskσ, hNS, hNN, hND, hUS, hUN, hUD, hCount⟩
  have hRowsυ : Represents "ell.u" (List.ofFn (selectedRowMass Y q)) υ := by
    simpa [mulVec_priceMask] using hRows
  have hOnesυ : Represents "fe.recovery.ones" (List.ofFn (ones n)) υ := by
    rcases hOnes with ⟨hs, hn, hd⟩
    exact ⟨(hApply.frame_arr _ (by decide)).trans hs,
      (hApply.frame_arr _ (by decide)).trans hn,
      (hApply.frame_arr _ (by decide)).trans hd⟩
  obtain ⟨θ, hSumRows, hSelectedValue, hArraysRows⟩ :=
    (RecoveryVectorSumRAM.sumVector_spec (selectedRowMass Y q)
      "ell.u" "fe.column.selected.total" B hRowH hSelectedRows
      hnB hWidth.selectedSum
      (by
        intro s hs t ht
        simp at hs ht
        rcases hs with rfl | rfl | rfl <;>
          rcases ht with rfl | rfl | rfl <;> decide))
      υ ⟨hRowsυ, hOnesυ, hCountυ⟩
  have hThroughRows := hApply.seq hSumRows
  have hMaskθ : Represents "fe.column.mask" (List.ofFn (priceMask q)) θ := by
    rcases hMaskσ with ⟨hs, hn, hd⟩
    exact ⟨(hThroughRows.frame_arr _ (by decide)).trans hs,
      (hThroughRows.frame_arr _ (by decide)).trans hn,
      (hThroughRows.frame_arr _ (by decide)).trans hd⟩
  have hOnesθ : Represents "fe.recovery.ones" (List.ofFn (ones n)) θ := by
    simpa only [Represents, hArraysRows] using hOnesυ
  have hCountθ : θ.vars "vec.n" = n :=
    (hSumRows.frame_var _ (by decide)).trans hCountυ
  obtain ⟨ξ, hSumMask, hMaskValue, _⟩ :=
    (RecoveryVectorSumRAM.sumVector_spec (priceMask q)
      "fe.column.mask" "fe.column.mask.total" B (by decide)
      (RecoveryPriceMaskRAM.priceMask_height q)
      hnB hWidth.maskSum
      (by
        intro s hs t ht
        simp at hs ht
        rcases hs with rfl | rfl | rfl <;>
          rcases ht with rfl | rfl | rfl <;> decide))
      θ ⟨hMaskθ, hOnesθ, hCountθ⟩
  have hSelectedValueξ : Value "fe.column.selected.total" (selectedMassTotal Y q) ξ := by
    simpa only [Value, selectedMassTotal,
      hSumMask.frame_var ("fe.column.selected.total" ++ ".s") (by decide),
      hSumMask.frame_var ("fe.column.selected.total" ++ ".n") (by decide),
      hSumMask.frame_var ("fe.column.selected.total" ++ ".d") (by decide)] using hSelectedValue
  obtain ⟨τ, hDifference, hDeficit⟩ :=
    (RecoveryDeficitDifferenceRAM.subtractTotals_spec
      (maskTotal q) (selectedMassTotal Y q) B (totalHeight n H)
      hWidth.difference
      (height_mono _ hMaskTotal (Nat.le_max_left _ _))
      (height_mono _ hSelectedTotal (Nat.le_max_right _ _)))
      ξ ⟨by simpa [maskTotal] using hMaskValue, hSelectedValueξ⟩
  have hRun : Run B selectedDeficitRAM σ τ (selectedDeficitCost n H) := by
    simpa [selectedDeficitRAM, selectedDeficitCost, vectorSumCost,
      Nat.add_assoc] using
      hApply.seq (hSumRows.seq (hSumMask.seq hDifference))
  refine ⟨τ, hRun, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [selectedDeficit_eq_difference] using hDeficit
  · intro i
    simpa only [Slice,
      hRun.frame_arr ("ell.shape" ++ ".s") (by decide),
      hRun.frame_arr ("ell.shape" ++ ".n") (by decide),
      hRun.frame_arr ("ell.shape" ++ ".d") (by decide)] using hMatrix i
  · rcases hMaskσ with ⟨hs, hn, hd⟩
    exact ⟨(hRun.frame_arr _ (by decide)).trans hs,
      (hRun.frame_arr _ (by decide)).trans hn,
      (hRun.frame_arr _ (by decide)).trans hd⟩
  · rcases hOnes with ⟨hs, hn, hd⟩
    exact ⟨(hRun.frame_arr _ (by decide)).trans hs,
      (hRun.frame_arr _ (by decide)).trans hn,
      (hRun.frame_arr _ (by decide)).trans hd⟩
  · exact (hRun.frame_var "vec.n" (by decide)).trans hCount

end RecoverySelectedDeficitRAM
end FairDivision.FE.Hardness
