import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryBudgetMatrixForm
import Lax109476Proofs.RamRationalScalars
import Lax109476Proofs.RamFractionInterface
import Lax808846Proofs.Frame
import Mathlib.Tactic

/-!
# Subtract the two computed selected-column totals

The mask total and retained selected mass are computed by imported
vector arithmetic.  This fixed scalar command subtracts them and
retains exactly the selected deficit used in the column LP.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RecoveryDeficitDifferenceRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RamFractionInterface
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds

/-- The saved totals are read only once each. -/
def subtractTotals : Com :=
  .seq (readLeft "fe.column.mask.total")
    (.seq (readRight "fe.column.selected.total")
      (.seq subtractFraction (save "fe.column.deficit")))

theorem subtractTotals_spec
    (maskMass retainedMass : ℚ) (B H : ℕ)
    (hArithmetic : 2 * H ^ 2 + 3 < B)
    (hMask : Height maskMass H)
    (hRetained : Height retainedMass H) :
    Spec B
      (fun σ => Value "fe.column.mask.total" maskMass σ ∧
        Value "fe.column.selected.total" retainedMass σ)
      subtractTotals
      (fun _ τ => Value "fe.column.deficit"
          (maskMass - retainedMass) τ)
      (72 * H.size + 118) := by
  have hB : 1 < B := by nlinarith
  have hHB : H < B := by nlinarith
  have hDifference := height_sub maskMass retainedMass H H hMask hRetained
  have hDifferenceB : 2 * H * H < B := by nlinarith
  intro σ ⟨hMaskσ, hRetainedσ⟩
  obtain ⟨υ, hReadMask, hLeft⟩ :=
    (readLeft_spec B "fe.column.mask.total" maskMass hB
      (hMask.1.trans_lt hHB) (hMask.2.trans_lt hHB)
      (by
        intro s hs t ht
        simp [Lax109476Proofs.RamCopy.suffixes] at hs ht
        rcases hs with rfl | rfl | rfl <;>
          rcases ht with rfl | rfl | rfl <;> decide)) σ hMaskσ
  have hRetainedυ : Value "fe.column.selected.total" retainedMass υ := by
    simpa only [Value,
      hReadMask.frame_var ("fe.column.selected.total" ++ ".s") (by decide),
      hReadMask.frame_var ("fe.column.selected.total" ++ ".n") (by decide),
      hReadMask.frame_var ("fe.column.selected.total" ++ ".d") (by decide)] using hRetainedσ
  obtain ⟨θ, hReadRetained, hRight⟩ :=
    (readRight_spec B "fe.column.selected.total" retainedMass hB
      (hRetained.1.trans_lt hHB) (hRetained.2.trans_lt hHB)
      (by
        intro s hs t ht
        simp [Lax109476Proofs.RamCopy.suffixes] at hs ht
        rcases hs with rfl | rfl | rfl <;>
          rcases ht with rfl | rfl | rfl <;> decide)) υ hRetainedυ
  have hLeftθ : LeftValue maskMass θ := by
    simpa only [LeftValue,
      hReadRetained.frame_var "left.s" (by decide),
      hReadRetained.frame_var "left.n" (by decide),
      hReadRetained.frame_var "left.d" (by decide)] using hLeft
  obtain ⟨ξ, hSubtract, hFraction⟩ :=
    (subtract_spec B H maskMass retainedMass hArithmetic hMask hRetained)
      θ ⟨hLeftθ, hRight⟩
  obtain ⟨τ, hSave, hDeficit⟩ :=
    (save_spec B "fe.column.deficit" (maskMass - retainedMass) hB
      (hDifference.1.trans_lt hDifferenceB)
      (hDifference.2.trans_lt hDifferenceB)
      (by
        intro s hs t ht
        simp at hs ht
        rcases hs with rfl | rfl | rfl <;>
          rcases ht with rfl | rfl | rfl <;> decide)) ξ hFraction
  refine ⟨τ, ?_, hDeficit⟩
  have hCost : 6 + (6 + ((72 * H.size + 100) + 6)) = 72 * H.size + 118 := by omega
  simpa only [subtractTotals, hCost] using
    hReadMask.seq (hReadRetained.seq (hSubtract.seq hSave))

end RecoveryDeficitDifferenceRAM
end FairDivision.FE.Hardness
