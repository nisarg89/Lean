import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryThresholdPrefixTableRAM
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryExactTableRAM
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryOutputTableRAM
import Mathlib.Tactic

/-!
# Full physical coordinate-decoder gate bank

The threshold table is copied from its standalone immutable bank;
then the exact-count and output-bit regions are emitted in order.
The resulting `decoder.*` arrays are exactly the represented
`unaryDecoderCircuit`.  This module assumes the scalar constants and
array capacities have already been initialized.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerUnaryDecoderGateBankRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerUnaryThresholdPrefixTableRAM
open StrongSpernerUnaryExactTableRAM
open StrongSpernerUnaryOutputTableRAM
open StrongSpernerUnaryOutputRowRAM
open StrongSpernerLabelBoolGateLoadRAM
open StrongSpernerDecoderBoolGateStoreRAM

def emitUnaryDecoderGateBank : Com :=
  .seq copyUnaryThresholdPrefixTable
    (.seq emitUnaryExactTable
      emitUnaryOutputTable)

theorem emitUnaryDecoderGateBank_spec
    (M B : ℕ) (hM : 2 ≤ M)
    (hB : 7 < B)
    (hInputB : M < B)
    (hCountLimitB : M + 1 < B)
    (hBitLimitB : Nat.size M < B)
    (hThresholdB :
      unaryDecoderThresholdGates M < B)
    (hLastRowBaseB :
      M + 2 * ((M + 1) * M) < B)
    (hOutputBaseB : outputBase M < B)
    (hDecoderB : unaryDecoderGates M < B)
    (hExactBounds : ∀ count : Fin (M + 1),
      2 * count.val < B ∧
      M + 2 * ((M + 1) * M) +
        2 * count.val < B ∧
      M + 2 * ((M + 1) * M) +
        2 * count.val + 3 < B ∧
      unaryDecoderThresholdGates M +
        2 * count.val < B)
    (hOutputBounds : ∀
      (bit : Fin (Nat.size M))
      (count : Fin (M + 1)),
      2 * count.val < B ∧
      unaryDecoderThresholdGates M +
        2 * count.val < B ∧
      unaryDecoderThresholdGates M +
        2 * count.val + 1 < B ∧
      (M + 1) * bit.val < B ∧
      outputBase M +
        (M + 1) * bit.val < B ∧
      outputBase M +
        (M + 1) * bit.val +
        (count.val - 1) < B) :
    let T := unaryThresholdCircuit M
    let Q := unaryDecoderCircuit M hM
    Spec B
      (fun σ =>
        LabelBoolGateArrays T σ ∧
        DecoderBoolGatePrefixes Q 0 σ ∧
        σ.vars "raw.gate.i" = 0 ∧
        σ.vars "unary.threshold.gate.limit" =
          unaryDecoderThresholdGates M ∧
        σ.vars "unary.count.limit" = M + 1 ∧
        σ.vars "unary.bit.limit" = Nat.size M ∧
        σ.vars "unary.M" = M ∧
        σ.vars "unary.lastRowBase" =
          M + 2 * ((M + 1) * M) ∧
        σ.vars "unary.exactBase" =
          unaryDecoderThresholdGates M ∧
        σ.vars "unary.outputBase" =
          outputBase M ∧
        σ.vars "unary.rowStride" = M + 1)
      emitUnaryDecoderGateBank
      (fun σ τ =>
        DecoderBoolGateArrays Q τ ∧
        τ.vars "raw.gate.i" =
          unaryDecoderGates M ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (((26 + 4) *
          unaryDecoderThresholdGates M + 6) +
        ((334 + 4) * (M + 1) + 6) +
        ((((87 + 4) * (M + 1) + 6 +
          4 + 4) * Nat.size M) + 6)) := by
  dsimp
  intro σ ⟨hLabelσ, hEmptyσ,
    hCursorσ, hThresholdLimitσ,
    hCountLimitσ, hBitLimitσ,
    hMσ, hLastRowσ,
    hExactBaseσ, hOutputBaseσ,
    hStrideσ⟩
  let T := unaryThresholdCircuit M
  let Q := unaryDecoderCircuit M hM
  obtain ⟨υ, rPrefix, _, hPrefixυ,
    hCursorυ, _, hinυ, houtυ⟩ :=
    (copyUnaryThresholdPrefixTable_spec
      M B hM hB hInputB
      hThresholdB hDecoderB)
      σ ⟨hLabelσ, hThresholdLimitσ,
        hCursorσ, hEmptyσ⟩
  have hCountLimitυ :
      υ.vars "unary.count.limit" = M + 1 := by
    rw [rPrefix.frame_var "unary.count.limit"
      (by decide)]
    exact hCountLimitσ
  have hMυ : υ.vars "unary.M" = M := by
    rw [rPrefix.frame_var "unary.M"
      (by decide)]
    exact hMσ
  have hLastRowυ :
      υ.vars "unary.lastRowBase" =
        M + 2 * ((M + 1) * M) := by
    rw [rPrefix.frame_var "unary.lastRowBase"
      (by decide)]
    exact hLastRowσ
  have hExactBaseυ :
      υ.vars "unary.exactBase" =
        unaryDecoderThresholdGates M := by
    rw [rPrefix.frame_var "unary.exactBase"
      (by decide)]
    exact hExactBaseσ
  obtain ⟨θ, rExact, hPrefixθ,
    hCursorθ, _, hinθ, houtθ⟩ :=
    (emitUnaryExactTable_spec
      M B hM hB hInputB
      hCountLimitB hDecoderB
      hLastRowBaseB hThresholdB
      hExactBounds)
      υ ⟨hCountLimitυ, hMυ,
        hLastRowυ, hExactBaseυ,
        hCursorυ, hPrefixυ⟩
  have hBitLimitθ :
      θ.vars "unary.bit.limit" =
        Nat.size M := by
    rw [rExact.frame_var "unary.bit.limit"
      (by decide),
      rPrefix.frame_var "unary.bit.limit"
        (by decide)]
    exact hBitLimitσ
  have hCountLimitθ :
      θ.vars "unary.count.limit" =
        M + 1 := by
    rw [rExact.frame_var "unary.count.limit"
      (by decide)]
    exact hCountLimitυ
  have hExactBaseθ :
      θ.vars "unary.exactBase" =
        unaryDecoderThresholdGates M := by
    rw [rExact.frame_var "unary.exactBase"
      (by decide)]
    exact hExactBaseυ
  have hOutputBaseθ :
      θ.vars "unary.outputBase" =
        outputBase M := by
    rw [rExact.frame_var "unary.outputBase"
      (by decide),
      rPrefix.frame_var "unary.outputBase"
        (by decide)]
    exact hOutputBaseσ
  have hStrideθ :
      θ.vars "unary.rowStride" =
        M + 1 := by
    rw [rExact.frame_var "unary.rowStride"
      (by decide),
      rPrefix.frame_var "unary.rowStride"
        (by decide)]
    exact hStrideσ
  obtain ⟨τ, rOutput, hArraysτ,
    hCursorτ, _, hinτ, houtτ⟩ :=
    (emitUnaryOutputTable_spec
      M B hM hB hInputB
      hDecoderB hBitLimitB
      hCountLimitB hThresholdB
      hOutputBaseB hOutputBounds)
      θ ⟨hBitLimitθ, hCountLimitθ,
        hExactBaseθ, hOutputBaseθ,
        hStrideθ, hCursorθ, hPrefixθ⟩
  exact ⟨τ,
    by simpa [emitUnaryDecoderGateBank, Nat.add_assoc]
      using rPrefix.seq
        (rExact.seq rOutput),
    hArraysτ, hCursorτ,
    by rw [hinτ, hinθ, hinυ],
    by rw [houtτ, houtθ, houtυ]⟩

end StrongSpernerUnaryDecoderGateBankRAM
end FairDivision.FE.Hardness
