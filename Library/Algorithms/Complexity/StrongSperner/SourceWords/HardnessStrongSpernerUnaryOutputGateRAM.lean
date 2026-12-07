import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryOutputBitRAM
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryOutputAddressRAM
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryOutputFieldsRAM
import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerDecoderBoolGateStoreRAM
import Mathlib.Tactic

/-!
# One physical output-bit OR-chain gate

The fixed command extracts the selected binary bit, computes both
possible gate addresses, selects the appropriate record, and stores
its three fields in the full coordinate decoder bank.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerUnaryOutputGateRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerUnaryOutputBitRAM
open StrongSpernerUnaryOutputBitArithmetic
open StrongSpernerUnaryOutputAddressRAM
open StrongSpernerUnaryOutputFieldsRAM
open StrongSpernerUnaryExactOutputNumericFields
open StrongSpernerDecoderBoolGateStoreRAM
open StrongSpernerGenericBoolGateMemory
open StrongSpernerUnaryGateNumeric

def emitUnaryOutputGate : Com :=
  .seq extractUnaryOutputBit
    (.seq prepareUnaryOutputAddresses
      (.seq chooseUnaryOutputFields
        storeDecoderGateTriple))

theorem emitUnaryOutputGate_spec
    {M B : ℕ} (hM : 2 ≤ M)
    (bit : Fin (Nat.size M))
    (count : Fin (M + 1))
    (hB : 7 < B)
    (hInputB : M < B)
    (hGateB : unaryDecoderGates M < B)
    (hBitB : bit.val < B)
    (hCountB : count.val < B)
    (hExactBaseB :
      unaryDecoderThresholdGates M < B)
    (hOutputBaseB :
      unaryDecoderThresholdGates M +
        unaryDecoderExactGates M < B)
    (hStrideB : M + 1 < B)
    (hTwiceB : 2 * count.val < B)
    (hExactSumB :
      unaryDecoderThresholdGates M +
        2 * count.val < B)
    (hExactGateB :
      unaryDecoderThresholdGates M +
        2 * count.val + 1 < B)
    (hBitStrideB : (M + 1) * bit.val < B)
    (hPreviousSumB :
      unaryDecoderThresholdGates M +
        unaryDecoderExactGates M +
        (M + 1) * bit.val < B)
    (hPreviousB :
      unaryDecoderThresholdGates M +
        unaryDecoderExactGates M +
        (M + 1) * bit.val +
        (count.val - 1) < B) :
    let Q := unaryDecoderCircuit M hM
    let j := unaryDecoderOutputGate bit count
    Spec B
      (fun σ =>
        σ.vars "raw.gate.i" = j.val ∧
        σ.vars "unary.count" = count.val ∧
        σ.vars "unary.bit" = bit.val ∧
        σ.vars "unary.exactBase" =
          unaryDecoderThresholdGates M ∧
        σ.vars "unary.outputBase" =
          unaryDecoderThresholdGates M +
            unaryDecoderExactGates M ∧
        σ.vars "unary.rowStride" = M + 1 ∧
        DecoderBoolGatePrefixes Q j.val σ)
      emitUnaryOutputGate
      (fun σ τ =>
        DecoderBoolGatePrefixes Q
          (j.val + 1) τ ∧
        τ.vars "raw.gate.i" = j.val ∧
        τ.vars "unary.count" = count.val ∧
        τ.vars "unary.bit" = bit.val ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      79 := by
  dsimp
  intro σ ⟨hCursorσ, hCountσ, hBitσ,
    hExactBaseσ, hOutputBaseσ,
    hStrideσ, hPrefixσ⟩
  let Q := unaryDecoderCircuit M hM
  let j := unaryDecoderOutputGate bit count
  obtain ⟨υ, rBit, hValueυ,
    hCountυ, hBitυ, hCoordυ,
    hArrυ, hinυ, houtυ⟩ :=
    (extractUnaryOutputBit_spec
      B count.val bit.val (by omega)
      hCountB hBitB)
      σ ⟨hCountσ, hBitσ⟩
  have hExactBaseυ :
      υ.vars "unary.exactBase" =
        unaryDecoderThresholdGates M := by
    rw [rBit.frame_var "unary.exactBase"
      (by decide)]
    exact hExactBaseσ
  have hOutputBaseυ :
      υ.vars "unary.outputBase" =
        unaryDecoderThresholdGates M +
          unaryDecoderExactGates M := by
    rw [rBit.frame_var "unary.outputBase"
      (by decide)]
    exact hOutputBaseσ
  have hStrideυ : υ.vars "unary.rowStride" =
      M + 1 := by
    rw [rBit.frame_var "unary.rowStride"
      (by decide)]
    exact hStrideσ
  obtain ⟨θ, rAddress, hExactθ,
    hPreviousθ, hCountθ, hBitθ,
    hArrθ, hinθ, houtθ⟩ :=
    (prepareUnaryOutputAddresses_spec
      B count.val bit.val M
      (by omega) hCountB hBitB
      hExactBaseB hOutputBaseB
      hStrideB hTwiceB hExactSumB
      hExactGateB hBitStrideB
      hPreviousSumB hPreviousB)
      υ ⟨hCountυ, hBitυ, hCoordυ,
        hExactBaseυ, hOutputBaseυ,
        hStrideυ⟩
  have hValueθ : θ.vars "unary.bitValue" =
      outputBitRemainder
        count.val bit.val := by
    rw [rAddress.frame_var "unary.bitValue"
      (by decide)]
    exact hValueυ
  have hValueB : θ.vars "unary.bitValue" < B := by
    rw [hValueθ, outputBitRemainder_eq_mod]
    have hlt := Nat.mod_lt
      ((count.val - 1) / 2 ^ bit.val)
      (by omega : 0 < 2)
    omega
  obtain ⟨κ, rFields, hTripleκ,
    hArrκ, hinκ, houtκ⟩ :=
    (chooseUnaryOutputFields_spec
      M B count.val bit.val
      (θ.vars "unary.bitValue") hB
      hCountB hValueB
      hExactGateB hPreviousB)
      θ ⟨hCountθ, rfl,
        hExactθ, hPreviousθ⟩
  have hTripleTyped :
      (κ.vars "source.kind",
       κ.vars "source.arg0",
       κ.vars "source.arg1") =
      outputBitTriple M bit.val count.val
        (unaryDecoderCountBit hM count bit) := by
    rw [hTripleκ, hValueθ]
    exact congrArg
      (outputBitTriple M bit.val count.val)
      (unaryDecoderCountBit_remainder
        hM count bit).symm
  have hCursorκ : κ.vars "raw.gate.i" =
      j.val := by
    rw [rFields.frame_var "raw.gate.i"
      (by decide),
      rAddress.frame_var "raw.gate.i"
        (by decide),
      rBit.frame_var "raw.gate.i"
        (by decide)]
    exact hCursorσ
  have hPrefixκ : DecoderBoolGatePrefixes Q
      j.val κ := by
    rcases hPrefixσ with ⟨hk, ha0, ha1⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hArrκ, hArrθ, hArrυ]; exact hk
    · rw [hArrκ, hArrθ, hArrυ]; exact ha0
    · rw [hArrκ, hArrθ, hArrυ]; exact ha1
  have hSemantic :=
    unaryDecoderOutputGate_triple
      hM bit count
  have hRegisters : GenericBoolGateRegisters
      Q j κ := by
    refine ⟨hCursorκ, ?_, ?_, ?_⟩
    · exact (congrArg (fun x => x.1)
        hTripleTyped).trans
        (congrArg (fun x => x.1)
          hSemantic).symm
    · exact (congrArg (fun x => x.2.1)
        hTripleTyped).trans
        (congrArg (fun x => x.2.1)
          hSemantic).symm
    · exact (congrArg (fun x => x.2.2)
        hTripleTyped).trans
        (congrArg (fun x => x.2.2)
          hSemantic).symm
  obtain ⟨τ, rStore, hPrefixτ,
    _, hinτ, houtτ⟩ :=
    (storeDecoderBoolGateTriple_spec
      Q j hB hInputB hGateB)
      κ ⟨hRegisters, hPrefixκ⟩
  have rBefore := rBit.seq
    (rAddress.seq rFields)
  have hCursorτ : τ.vars "raw.gate.i" =
      j.val := by
    rw [rStore.frame_var "raw.gate.i"
      (by decide),
      rBefore.frame_var "raw.gate.i"
        (by decide)]
    exact hCursorσ
  have hCountτ : τ.vars "unary.count" =
      count.val := by
    rw [rStore.frame_var "unary.count"
      (by decide),
      rFields.frame_var "unary.count"
        (by decide)]
    exact hCountθ
  have hBitτ : τ.vars "unary.bit" =
      bit.val := by
    rw [rStore.frame_var "unary.bit"
      (by decide),
      rFields.frame_var "unary.bit"
        (by decide)]
    exact hBitθ
  exact ⟨τ,
    by simpa [emitUnaryOutputGate]
      using rBit.seq (rAddress.seq
        (rFields.seq rStore)),
    hPrefixτ, hCursorτ, hCountτ,
    hBitτ,
    by rw [hinτ, hinκ, hinθ, hinυ],
    by rw [houtτ, houtκ, houtθ, houtυ]⟩

end StrongSpernerUnaryOutputGateRAM
end FairDivision.FE.Hardness
