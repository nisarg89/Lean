import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerDecoderBoolGateLoadRAM
import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerCorrectedDecoderPrefixFields
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerParallelGateAddressRAM
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerParallelOperandShiftRAM
import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerLabelBoolGateStoreRAM
import Mathlib.Tactic

/-!
# One physical coordinate decoder gate in the corrected label bank

The immutable decoder record is loaded, its input and gate references
are shifted by the coordinate block, and the result is stored at the
same numeric address in the full corrected unary label circuit.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerCorrectedDecoderCopyRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerRawGateArraysRAM
open StrongSpernerDecoderBoolGateLoadRAM
open StrongSpernerDecoderBoolGateStoreRAM
open StrongSpernerCorrectedDecoderPrefixFields
open StrongSpernerParallelGateAddressRAM
open StrongSpernerParallelOperandShiftRAM
open StrongSpernerParallelNumericGateArrays
open StrongSpernerLabelBoolGateStoreRAM
open StrongSpernerGenericBoolGateMemory

def copyOneCorrectedDecoderGate : Com :=
  .seq loadDecoderBooleanGate
    (.seq prepareParallelGateAddress
      (.seq shiftParallelOperands
        storeLabelGateTriple))

theorem copyOneCorrectedDecoderGate_spec
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (copy : Fin N)
    (i : Fin (unaryDecoderGates M))
    (hB : 9 < B)
    (hMInput : M < B)
    (hDecoder : unaryDecoderGates M < B)
    (hNInput : N * M < B)
    (hNDecoder : N * unaryDecoderGates M < B)
    (hCorrected :
      N * unaryDecoderGates M + gates + N * 4 < B)
    (hinputOffsetB : M * copy.val < B)
    (hgateOffsetB :
      unaryDecoderGates M * copy.val < B)
    (hinputSumB :
      boolFirstOperand
        ((unaryDecoderCircuit M hM).gate i) +
        M * copy.val < B)
    (hgateSum0B :
      boolFirstOperand
        ((unaryDecoderCircuit M hM).gate i) +
        unaryDecoderGates M * copy.val < B)
    (hgateSum1B :
      boolSecondOperand
        ((unaryDecoderCircuit M hM).gate i) +
        unaryDecoderGates M * copy.val < B) :
    let Q := unaryDecoderCircuit M hM
    let P := C.unaryCorrectedLabelCircuit hM
    let address0 := finProdFinEquiv (copy, i)
    let address := unaryCorrectedOldGate (N := N)
      (FairDivision.FE.BoolCircuit.composeLeftGate
        (gb := gates) address0)
    Spec B
      (fun σ =>
        DecoderBoolGateArrays Q σ ∧
        σ.vars "parallel.copy" = copy.val ∧
        σ.vars "parallel.gate.i" = i.val ∧
        σ.vars "label.input.count" = M ∧
        σ.vars "label.gate.count" =
          unaryDecoderGates M ∧
        LabelBoolGatePrefixes P address.val σ)
      copyOneCorrectedDecoderGate
      (fun σ τ =>
        DecoderBoolGateArrays Q τ ∧
        LabelBoolGatePrefixes P
          (address.val + 1) τ ∧
        τ.vars "parallel.copy" = copy.val ∧
        τ.vars "parallel.gate.i" = i.val ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (9 + 12 + 20 + 9) := by
  dsimp
  intro σ ⟨hDecoderσ, hCopyσ, hiσ,
    hInputCountσ, hGateCountσ,
    hPrefixσ⟩
  let Q := unaryDecoderCircuit M hM
  let P := C.unaryCorrectedLabelCircuit hM
  let address0 : Fin (N * unaryDecoderGates M) :=
    finProdFinEquiv (copy, i)
  let address := unaryCorrectedOldGate (N := N)
    (FairDivision.FE.BoolCircuit.composeLeftGate
      (gb := gates) address0)
  obtain ⟨υ, rLoad, hRegυ,
    hDecoderυ, hinυ, houtυ⟩ :=
    (loadDecoderBoolGate_spec Q i
      (by omega) hMInput hDecoder)
      σ ⟨hDecoderσ, hiσ⟩
  have hInputCountυ :
      υ.vars "label.input.count" = M := by
    rw [rLoad.frame_var "label.input.count"
      (by decide)]
    exact hInputCountσ
  have hGateCountυ :
      υ.vars "label.gate.count" =
        unaryDecoderGates M := by
    rw [rLoad.frame_var "label.gate.count"
      (by decide)]
    exact hGateCountσ
  have hCopyυ : υ.vars "parallel.copy" =
      copy.val := by
    rw [rLoad.frame_var "parallel.copy"
      (by decide)]
    exact hCopyσ
  have hPrefixυ : LabelBoolGatePrefixes P
      address.val υ := by
    rcases hPrefixσ with ⟨hk, ha0, ha1⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [rLoad.frame_arr "label.kind"
        (by decide)]
      exact hk
    · rw [rLoad.frame_arr "label.arg0"
        (by decide)]
      exact ha0
    · rw [rLoad.frame_arr "label.arg1"
        (by decide)]
      exact ha1
  obtain ⟨θ, rAddress, hInputOffsetθ,
    hGateOffsetθ, hAddressθ,
    hiθ, hCopyθ, hArrθ,
    hinθ, houtθ⟩ :=
    (prepareParallelGateAddress_spec
      B M (unaryDecoderGates M)
      copy.val i.val hMInput hDecoder
      (copy.isLt.trans (by omega))
      (i.isLt.trans hDecoder)
      hinputOffsetB hgateOffsetB
      (address0.isLt.trans hNDecoder))
      υ ⟨hInputCountυ, hGateCountυ,
        hCopyυ, hRegυ.1⟩
  have hKindθ : θ.vars "source.kind" =
      boolKind (Q.gate i) := by
    rw [rAddress.frame_var "source.kind"
      (by decide)]
    exact hRegυ.2.1
  have hArg0θ : θ.vars "source.arg0" =
      boolFirstOperand (Q.gate i) := by
    rw [rAddress.frame_var "source.arg0"
      (by decide)]
    exact hRegυ.2.2.1
  have hArg1θ : θ.vars "source.arg1" =
      boolSecondOperand (Q.gate i) := by
    rw [rAddress.frame_var "source.arg1"
      (by decide)]
    exact hRegυ.2.2.2
  have hPrefixθ : LabelBoolGatePrefixes P
      address.val θ := by
    simpa [LabelBoolGatePrefixes, hArrθ]
      using hPrefixυ
  obtain ⟨lambdaState, rShift, hKindAfter,
    hArg0After, hArg1After, hArrAfter,
    hinAfter, houtAfter⟩ :=
    (shiftParallelOperands_spec
      B M (unaryDecoderGates M)
      copy.val (boolKind (Q.gate i))
      (boolFirstOperand (Q.gate i))
      (boolSecondOperand (Q.gate i))
      (by omega) (boolKind_lt_seven _)
      (by cases Q.gate i <;> simp [boolKind, boolFirstOperand])
      (by cases Q.gate i <;> simp [boolKind, boolSecondOperand])
      (boolOperands_bounded (Q.gate i)
        hMInput hDecoder (by omega)).1
      (boolOperands_bounded (Q.gate i)
        hMInput hDecoder (by omega)).2
      hinputOffsetB hgateOffsetB
      hinputSumB hgateSum0B hgateSum1B)
      θ ⟨hKindθ, hArg0θ, hArg1θ,
        hInputOffsetθ, hGateOffsetθ⟩
  have hAddressAfter : lambdaState.vars "raw.gate.i" =
      address.val := by
    rw [rShift.frame_var "raw.gate.i"
      (by decide), hAddressθ]
    calc
      i.val + unaryDecoderGates M * copy.val =
          address0.val :=
        (finProdFinEquiv_numeric copy i).symm
      _ = address.val :=
        (correctedParallelDecoder_address
          (gates := gates) address0).symm
  have hPrefixAfter : LabelBoolGatePrefixes P
      address.val lambdaState := by
    simpa [LabelBoolGatePrefixes, hArrAfter]
      using hPrefixθ
  obtain ⟨hKindParallel, hArg0Parallel,
    hArg1Parallel⟩ :=
    parallelBoolCircuit_columns Q copy i
  have hCorrectedFields :=
    correctedParallelDecoder_fields C hM address0
  have hRegistersP : GenericBoolGateRegisters
      P address lambdaState := by
    refine ⟨hAddressAfter, ?_, ?_, ?_⟩
    · exact hKindAfter.trans
        (hKindParallel.symm.trans
          (congrArg (fun x => x.1)
            hCorrectedFields).symm)
    · exact hArg0After.trans
        (hArg0Parallel.symm.trans
          (congrArg (fun x => x.2.1)
            hCorrectedFields).symm)
    · exact hArg1After.trans
        (hArg1Parallel.symm.trans
          (congrArg (fun x => x.2.2)
            hCorrectedFields).symm)
  obtain ⟨τ, rStore, hPrefixτ,
    _, hinτ, houtτ⟩ :=
    (storeLabelBoolGateTriple_spec P address
      (by omega) hNInput hCorrected)
      lambdaState ⟨hRegistersP, hPrefixAfter⟩
  have hDecoderτ : DecoderBoolGateArrays Q τ := by
    have hDecoderAfter : DecoderBoolGateArrays Q lambdaState := by
      simpa [DecoderBoolGateArrays,
        hArrAfter, hArrθ] using hDecoderυ
    rcases hDecoderAfter with ⟨hk, ha0, ha1⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [rStore.frame_arr "decoder.kind"
        (by decide)]
      exact hk
    · rw [rStore.frame_arr "decoder.arg0"
        (by decide)]
      exact ha0
    · rw [rStore.frame_arr "decoder.arg1"
        (by decide)]
      exact ha1
  have hCopyτ : τ.vars "parallel.copy" =
      copy.val := by
    rw [rStore.frame_var "parallel.copy"
      (by decide),
      rShift.frame_var "parallel.copy"
        (by decide)]
    exact hCopyθ
  have hiτ : τ.vars "parallel.gate.i" =
      i.val := by
    rw [rStore.frame_var "parallel.gate.i"
      (by decide),
      rShift.frame_var "parallel.gate.i"
        (by decide)]
    exact hiθ
  exact ⟨τ,
    by simpa [copyOneCorrectedDecoderGate]
      using rLoad.seq
        (rAddress.seq (rShift.seq rStore)),
    hDecoderτ, hPrefixτ, hCopyτ, hiτ,
    by rw [hinτ, hinAfter, hinθ, hinυ],
    by rw [houtτ, houtAfter, houtθ, houtυ]⟩

end StrongSpernerCorrectedDecoderCopyRAM
end FairDivision.FE.Hardness
