import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryDecoderGateBankRAM
import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerDecoderOutputMapTableRAM
import Mathlib.Tactic

/-!
# Decoder gate bank and binary-output lookup map

Both immutable banks needed by the corrected unary label constructor
are produced by one fixed RAM command. The second pass reads no
`decoder.*` array, so its exact output-map proof frames the first
bank. The source proof is uncompiled under the zero-build instruction.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerUnaryDecoderAndOutputMapRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerUnaryDecoderGateBankRAM
open StrongSpernerDecoderOutputMapTableRAM
open StrongSpernerDecoderBoolGateStoreRAM
open StrongSpernerLabelBoolGateLoadRAM
open StrongSpernerUnaryOutputRowRAM
open StrongSpernerDecoderOutputMapNumeric

/-- Produce the decoder descriptors, then the addresses of its output
bits for each StrongSperner input coordinate. -/
def produceDecoderAndOutputMap : Com :=
  .seq emitUnaryDecoderGateBank emitDecoderOutputMapTable

/-- Exact immutable decoder and lookup banks. All loop bounds are
explicit, so the command itself is independent of the circuit. -/
theorem produceDecoderAndOutputMap_spec
    (N M B : ℕ) (hM : 2 ≤ M)
    (hB : 7 < B)
    (hInputB : M < B)
    (hCountLimitB : M + 1 < B)
    (hBitLimitB : Nat.size M < B)
    (hThresholdB : unaryDecoderThresholdGates M < B)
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
        (count.val - 1) < B)
    (hNB : N < B)
    (hNBitsB : N * Nat.size M < B)
    (hMapOutputBaseB :
      unaryDecoderThresholdGates M +
        unaryDecoderExactGates M < B)
    (hStrideB : M + 1 < B)
    (hCoordBounds : ∀ coordinate : Fin N,
      Nat.size M * coordinate.val < B ∧
      unaryDecoderGates M * coordinate.val < B ∧
      unaryDecoderGates M * coordinate.val +
        unaryDecoderThresholdGates M +
        unaryDecoderExactGates M < B)
    (hCellBounds : ∀
      (coordinate : Fin N)
      (bit : Fin (Nat.size M)),
      (M + 1) * bit.val < B ∧
      unaryDecoderGates M * coordinate.val +
        unaryDecoderThresholdGates M +
        unaryDecoderExactGates M +
        (M + 1) * bit.val < B ∧
      decoderOutputAddress M coordinate.val
        bit.val < B) :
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
        σ.vars "unary.outputBase" = outputBase M ∧
        σ.vars "unary.rowStride" = M + 1 ∧
        σ.vars "unary.coordinate.limit" = N ∧
        σ.vars "unary.bitCount" = Nat.size M ∧
        σ.vars "unary.decoderGateCount" =
          unaryDecoderGates M ∧
        (σ.arrs "unary.decoderOutput").length =
          N * Nat.size M)
      produceDecoderAndOutputMap
      (fun σ τ =>
        DecoderBoolGateArrays Q τ ∧
        τ.arrs "unary.decoderOutput" =
          decoderOutputWords N M ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (((26 + 4) *
          unaryDecoderThresholdGates M + 6) +
        ((334 + 4) * (M + 1) + 6) +
        ((((87 + 4) * (M + 1) + 6 +
          4 + 4) * Nat.size M) + 6) +
        ((((25 + 4) * Nat.size M + 6 +
          4 + 4) * N) + 6)) := by
  dsimp
  intro σ ⟨hTσ, hEmptyσ, hCursorσ,
    hThresholdσ, hCountσ, hBitσ,
    hMσ, hLastσ, hExactσ, hOutputσ,
    hStrideσ, hCoordσ, hBitCountσ,
    hDecoderCountσ, hMapLengthσ⟩
  obtain ⟨υ, rDecoder, hQυ,
    _, hinυ, houtυ⟩ :=
    (emitUnaryDecoderGateBank_spec M B hM
      hB hInputB hCountLimitB hBitLimitB
      hThresholdB hLastRowBaseB
      hOutputBaseB hDecoderB
      hExactBounds hOutputBounds)
      σ ⟨hTσ, hEmptyσ, hCursorσ,
        hThresholdσ, hCountσ, hBitσ,
        hMσ, hLastσ, hExactσ,
        hOutputσ, hStrideσ⟩
  have hMapPre :
      υ.vars "unary.coordinate.limit" = N ∧
      υ.vars "unary.bit.limit" = Nat.size M ∧
      υ.vars "unary.bitCount" = Nat.size M ∧
      υ.vars "unary.decoderGateCount" =
        unaryDecoderGates M ∧
      υ.vars "unary.outputBase" =
        unaryDecoderThresholdGates M +
          unaryDecoderExactGates M ∧
      υ.vars "unary.rowStride" = M + 1 ∧
      υ.vars "unary.M" = M ∧
      (υ.arrs "unary.decoderOutput").length =
        N * Nat.size M := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [rDecoder.frame_var
        "unary.coordinate.limit" (by decide)]
      exact hCoordσ
    · rw [rDecoder.frame_var
        "unary.bit.limit" (by decide)]
      exact hBitσ
    · rw [rDecoder.frame_var
        "unary.bitCount" (by decide)]
      exact hBitCountσ
    · rw [rDecoder.frame_var
        "unary.decoderGateCount" (by decide)]
      exact hDecoderCountσ
    · rw [rDecoder.frame_var
        "unary.outputBase" (by decide)]
      simpa [outputBase] using hOutputσ
    · rw [rDecoder.frame_var
        "unary.rowStride" (by decide)]
      exact hStrideσ
    · rw [rDecoder.frame_var
        "unary.M" (by decide)]
      exact hMσ
    · rw [rDecoder.frame_arr
        "unary.decoderOutput" (by decide)]
      exact hMapLengthσ
  obtain ⟨τ, rMap, hMapτ,
    _, hinτ, houtτ⟩ :=
    (emitDecoderOutputMapTable_spec
      N M B hM hB hNB hNBitsB
      hBitLimitB hDecoderB
      hMapOutputBaseB hStrideB hInputB
      hCoordBounds hCellBounds)
      υ hMapPre
  have hQτ : DecoderBoolGateArrays (unaryDecoderCircuit M hM) τ := by
    rcases hQυ with ⟨hk, hu, hv⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [rMap.frame_arr "decoder.kind"
        (by decide)]
      exact hk
    · rw [rMap.frame_arr "decoder.arg0"
        (by decide)]
      exact hu
    · rw [rMap.frame_arr "decoder.arg1"
        (by decide)]
      exact hv
  exact ⟨τ,
    by simpa [produceDecoderAndOutputMap,
      Nat.add_assoc] using
        rDecoder.seq rMap,
    hQτ, hMapτ,
    hinτ.trans hinυ,
    houtτ.trans houtυ⟩

end StrongSpernerUnaryDecoderAndOutputMapRAM
end FairDivision.FE.Hardness
