import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryThresholdInputTableRAM
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryThresholdTableRAM
import Mathlib.Tactic

/-!
# Full physical gate bank of the unary threshold circuit

The fixed input-gate prefix and the two-slot threshold-cell table
jointly write all three columns of `unaryThresholdCircuit M`. This is
the first of the three coordinate-decoder regions.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerUnaryThresholdGateBankRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerUnaryThresholdInputTableRAM
open StrongSpernerUnaryThresholdTableRAM
open StrongSpernerUnaryThresholdInteriorNumbers
open StrongSpernerLabelBoolGateStoreRAM

def emitUnaryThresholdGateBank : Com :=
  .seq emitUnaryThresholdInputs
    emitUnaryThresholdCells

theorem emitUnaryThresholdGateBank_spec
    (M B : ℕ)
    (hB : 7 < B)
    (hM : M < B)
    (hcount : M + 1 < B)
    (hstride : 2 * (M + 1) < B)
    (hgateB : unaryDecoderThresholdGates M < B)
    (hrowBounds : ∀ k : Fin (M + 1),
      (2 * (M + 1)) * k.val < B ∧
      thresholdCurrentRowBase M k.val < B ∧
      (2 * (M + 1)) * (k.val - 1) < B ∧
      thresholdPreviousRowBase M k.val < B)
    (hcellBounds : ∀ (k r : Fin (M + 1)),
      2 * r.val < B ∧
      thresholdPreviousRowBase M k.val +
        2 * r.val < B ∧
      thresholdPreviousRowBase M k.val +
        2 * r.val - 1 < B ∧
      thresholdPreviousRowBase M k.val +
        2 * r.val + 1 < B ∧
      thresholdCurrentRowBase M k.val +
        2 * r.val < B) :
    let Q := unaryThresholdCircuit M
    Spec B
      (fun σ =>
        LabelBoolGatePrefixes Q 0 σ ∧
        σ.vars "unary.input.count" = M ∧
        σ.vars "unary.row.count" = M + 1 ∧
        σ.vars "unary.threshold.count" =
          M + 1 ∧
        σ.vars "unary.M" = M ∧
        σ.vars "unary.rowStride" =
          2 * (M + 1) ∧
        σ.vars "raw.gate.i" = 0)
      emitUnaryThresholdGateBank
      (fun σ τ =>
        StrongSpernerLabelBoolGateLoadRAM.LabelBoolGateArrays Q τ ∧
        τ.vars "raw.gate.i" =
          unaryDecoderThresholdGates M ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (((15 + 8 + 4) * M + 6) +
        ((14 +
            ((2 + (4 + 40 + 30 + 9) + 4 + 2 +
                (4 + 40 + 30 + 9) + 4 + 4 + 4) *
              (M + 1) + 6) + 4 + 4) *
          (M + 1) + 6)) := by
  dsimp
  intro σ ⟨hprefixσ, hinputCountσ,
    hrowCountσ, hthresholdCountσ,
    hMσ, hstrideσ, hcursorσ⟩
  obtain ⟨υ, hrInputs, hprefixυ,
    hcursorυ, _, hinυ, houtυ⟩ :=
    (emitUnaryThresholdInputs_spec
      M B hB hM hgateB)
      σ ⟨hinputCountσ, hprefixσ, hcursorσ⟩
  have hrowCountυ : υ.vars "unary.row.count" =
      M + 1 := by
    rw [hrInputs.frame_var "unary.row.count"
      (by decide)]
    exact hrowCountσ
  have hthresholdCountυ :
      υ.vars "unary.threshold.count" =
        M + 1 := by
    rw [hrInputs.frame_var
      "unary.threshold.count" (by decide)]
    exact hthresholdCountσ
  have hMυ : υ.vars "unary.M" = M := by
    rw [hrInputs.frame_var "unary.M"
      (by decide)]
    exact hMσ
  have hstrideυ : υ.vars "unary.rowStride" =
      2 * (M + 1) := by
    rw [hrInputs.frame_var "unary.rowStride"
      (by decide)]
    exact hstrideσ
  obtain ⟨τ, hrCells, harraysτ,
    hcursorτ, _, hinτ, houtτ⟩ :=
    (emitUnaryThresholdCells_spec
      M B hB hM hcount hgateB
      hrowBounds hcellBounds)
      υ ⟨hrowCountυ,
        hthresholdCountυ, hMυ,
        hstrideυ, hcursorυ, hprefixυ⟩
  exact ⟨τ,
    by simpa [emitUnaryThresholdGateBank]
      using hrInputs.seq hrCells,
    harraysτ, hcursorτ,
    by rw [hinτ, hinυ],
    by rw [houtτ, houtυ]⟩

end StrongSpernerUnaryThresholdGateBankRAM
end FairDivision.FE.Hardness
