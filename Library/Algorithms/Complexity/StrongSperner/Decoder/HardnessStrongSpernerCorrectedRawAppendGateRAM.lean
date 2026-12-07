import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawGateLoadRAM
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawAppendFieldsRAM
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawAppendTranslationNumeric
import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerCorrectedRawAppendFields
import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerLabelBoolGateStoreRAM
import Mathlib.Tactic

/-!
# One original StrongSperner gate appended to the corrected label

The fixed command loads one public gate record, translates its
operands, computes its destination ordinal, and stores the exact
corrected-circuit record.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerCorrectedRawAppendGateRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerRawGateLoadRAM
open StrongSpernerRawAppendFieldsRAM
open StrongSpernerRawAppendTranslationNumeric
open StrongSpernerCorrectedRawAppendFields
open StrongSpernerDecoderOutputMapNumeric
open StrongSpernerLabelBoolGateStoreRAM
open StrongSpernerRawGateArraysRAM
open StrongSpernerRawDescriptorFinish
open StrongSpernerGenericBoolGateMemory

def emitCorrectedRawAppendGate : Com :=
  .seq
    (.assign "raw.gate.i"
      (.var "unary.original.i"))
    (.seq loadRawBooleanGate
      (.seq translateRawAppendFields
        (.seq
          (.assign "raw.gate.i"
            (.add (.var "unary.rawBase")
              (.var "unary.original.i")))
          storeLabelGateTriple)))

theorem emitCorrectedRawAppendGate_spec
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) (i : Fin gates)
    (hB : 9 < B)
    (hBinaryInputs : N * Nat.size M < B)
    (hUnaryInputs : N * M < B)
    (hOriginalGates : gates < B)
    (hRawBase : N * unaryDecoderGates M < B)
    (hCorrected :
      N * unaryDecoderGates M + gates + N * 4 < B)
    (hArg0Sum :
      boolFirstOperand (C.circuit.gate i) +
        N * unaryDecoderGates M < B)
    (hArg1Sum :
      boolSecondOperand (C.circuit.gate i) +
        N * unaryDecoderGates M < B) :
    let P := C.unaryCorrectedLabelCircuit hM
    let address := unaryCorrectedOldGate (N := N)
      (FairDivision.FE.BoolCircuit.composeRightGate
        (ga := N * unaryDecoderGates M) i)
    Spec B
      (fun σ =>
        RawSourceDescriptorArrays C σ ∧
        σ.arrs "unary.decoderOutput" =
          decoderOutputWords N M ∧
        σ.vars "unary.original.i" = i.val ∧
        σ.vars "unary.rawBase" =
          N * unaryDecoderGates M ∧
        σ.vars "parallel.inputOffset" = 0 ∧
        σ.vars "parallel.gateOffset" =
          N * unaryDecoderGates M ∧
        LabelBoolGatePrefixes P
          address.val σ)
      emitCorrectedRawAppendGate
      (fun σ τ =>
        RawSourceDescriptorArrays C τ ∧
        τ.arrs "unary.decoderOutput" =
          decoderOutputWords N M ∧
        LabelBoolGatePrefixes P
          (address.val + 1) τ ∧
        τ.vars "unary.original.i" = i.val ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (2 + 9 + 30 + 4 + 9) := by
  dsimp
  intro σ ⟨hRawσ, hMapσ,
    hOriginalσ, hBaseσ,
    hInputOffsetσ, hGateOffsetσ,
    hPrefixσ⟩
  let P := C.unaryCorrectedLabelCircuit hM
  let address := unaryCorrectedOldGate (N := N)
    (FairDivision.FE.BoolCircuit.composeRightGate
      (ga := N * unaryDecoderGates M) i)
  let g := C.circuit.gate i
  let mapped := mappedOriginalInput C i
  let rawBase := N * unaryDecoderGates M
  let sourceState := σ.setVar "raw.gate.i" i.val
  have eOriginal :
      (Expr.var "unary.original.i").evalB B σ = some i.val := by
    simpa [hOriginalσ] using
      (evalB_var (B := B) (σ := σ)
        (x := "unary.original.i")
        (by simpa [hOriginalσ] using
          i.isLt.trans hOriginalGates))
  have rSource : Run B
      (.assign "raw.gate.i"
        (.var "unary.original.i"))
      σ sourceState 2 := by
    simpa [sourceState, Expr.size] using
      Run.assign eOriginal
  have hRawSource :
      RawSourceDescriptorArrays C
        sourceState := by
    simpa [sourceState,
      RawSourceDescriptorArrays] using hRawσ
  obtain ⟨υ, rLoad, hRegυ,
    hRawυ, hinυ, houtυ⟩ :=
    (loadRawBooleanGate_spec C i (by omega)
      hBinaryInputs hOriginalGates)
      sourceState ⟨hRawSource,
        by simp [sourceState]⟩
  have hMapυ : υ.arrs "unary.decoderOutput" =
      decoderOutputWords N M := by
    rw [rLoad.frame_arr
      "unary.decoderOutput" (by decide)]
    simpa [sourceState] using hMapσ
  have hInputOffsetυ :
      υ.vars "parallel.inputOffset" = 0 := by
    rw [rLoad.frame_var
      "parallel.inputOffset" (by decide),
      rSource.frame_var
        "parallel.inputOffset" (by decide)]
    exact hInputOffsetσ
  have hGateOffsetυ :
      υ.vars "parallel.gateOffset" = rawBase := by
    rw [rLoad.frame_var
      "parallel.gateOffset" (by decide),
      rSource.frame_var
        "parallel.gateOffset" (by decide)]
    exact hGateOffsetσ
  have hMappedB : mapped < B :=
    mappedOriginalInput_bounded C hM i
      (by omega) hRawBase
  obtain ⟨hArg0B, hArg1B⟩ :=
    boolOperands_bounded g hBinaryInputs
      hOriginalGates (by omega)
  obtain ⟨θ, rTranslate, hTripleθ,
    hArrθ, hinθ, houtθ⟩ :=
    (translateRawAppendFields_spec
      N M B rawBase
      (boolKind g)
      (boolFirstOperand g)
      (boolSecondOperand g)
      mapped (by omega) (boolKind_lt_seven g)
      (by cases g <;> simp [boolKind, boolFirstOperand])
      (by cases g <;> simp [boolKind, boolSecondOperand])
      hArg0B hArg1B hRawBase
      hMappedB hArg0Sum hArg1Sum
      (by
        intro hk
        exact mappedOriginalInput_cell C i hk))
      υ ⟨hRegυ.2.1, hRegυ.2.2.1,
        hRegυ.2.2.2, hInputOffsetυ,
        hGateOffsetυ, hMapυ⟩
  have hFields :
      (θ.vars "source.kind",
       θ.vars "source.arg0",
       θ.vars "source.arg1") =
      (boolKind (P.gate address),
       boolFirstOperand (P.gate address),
       boolSecondOperand (P.gate address)) := by
    rw [hTripleθ,
      translatedOriginalTriple C hM i]
    exact (correctedOriginalGate_fields C hM i).symm
  have hOriginalθ :
      θ.vars "unary.original.i" = i.val := by
    rw [rTranslate.frame_var "unary.original.i"
      (by decide),
      rLoad.frame_var "unary.original.i"
        (by decide),
      rSource.frame_var "unary.original.i"
        (by decide)]
    exact hOriginalσ
  have hBaseθ :
      θ.vars "unary.rawBase" = rawBase := by
    rw [rTranslate.frame_var "unary.rawBase"
      (by decide),
      rLoad.frame_var "unary.rawBase"
        (by decide),
      rSource.frame_var "unary.rawBase"
        (by decide)]
    exact hBaseσ
  have hDest : address.val = rawBase + i.val :=
    correctedOriginalGate_address i
  have hDestB : rawBase + i.val < B := by
    rw [← hDest]
    exact address.isLt.trans hCorrected
  have eDest :
      (Expr.add (.var "unary.rawBase")
        (.var "unary.original.i")).evalB B θ =
          some (rawBase + i.val) := by
    have ebase :
        (Expr.var "unary.rawBase").evalB B θ = some rawBase := by
      simpa [hBaseθ] using
        (evalB_var (B := B) (σ := θ)
          (x := "unary.rawBase")
          (by simpa [hBaseθ] using hRawBase))
    have ei :
        (Expr.var "unary.original.i").evalB B θ = some i.val := by
      simpa [hOriginalθ] using
        (evalB_var (B := B) (σ := θ)
          (x := "unary.original.i")
          (by simpa [hOriginalθ] using
            i.isLt.trans hOriginalGates))
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) ebase ei
        (by simpa only [hBaseθ,
          hOriginalθ, Bop.apply_add]
          using hDestB))
  let κ := θ.setVar "raw.gate.i"
    (rawBase + i.val)
  have rDest : Run B
      (.assign "raw.gate.i"
        (.add (.var "unary.rawBase")
          (.var "unary.original.i")))
      θ κ 4 := by
    simpa [κ, Expr.size] using
      Run.assign eDest
  have hRegisters : GenericBoolGateRegisters
      P address κ := by
    refine ⟨by simpa [κ, hDest],
      ?_, ?_, ?_⟩
    · simpa [κ] using
        (congrArg (fun x => x.1) hFields)
    · simpa [κ] using
        (congrArg (fun x => x.2.1) hFields)
    · simpa [κ] using
        (congrArg (fun x => x.2.2) hFields)
  have hPrefixκ : LabelBoolGatePrefixes P
      address.val κ := by
    have hPrefixυ : LabelBoolGatePrefixes P
        address.val υ := by
      rcases hPrefixσ with ⟨hk, ha0, ha1⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [rLoad.frame_arr "label.kind"
          (by decide)]
        simpa [sourceState] using hk
      · rw [rLoad.frame_arr "label.arg0"
          (by decide)]
        simpa [sourceState] using ha0
      · rw [rLoad.frame_arr "label.arg1"
          (by decide)]
        simpa [sourceState] using ha1
    simpa [κ, LabelBoolGatePrefixes,
      hArrθ] using hPrefixυ
  obtain ⟨τ, rStore, hPrefixτ,
    _, hinτ, houtτ⟩ :=
    (storeLabelBoolGateTriple_spec
      P address (by omega) hUnaryInputs
      hCorrected)
      κ ⟨hRegisters, hPrefixκ⟩
  have hRawτ : RawSourceDescriptorArrays C τ := by
    have hRawκ : RawSourceDescriptorArrays C κ := by
      simpa [κ, RawSourceDescriptorArrays,
        hArrθ] using hRawυ
    rcases hRawκ with ⟨hk, ha0, ha1, ho⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [rStore.frame_arr "raw.kind"
        (by decide)]; exact hk
    · rw [rStore.frame_arr "raw.arg0"
        (by decide)]; exact ha0
    · rw [rStore.frame_arr "raw.arg1"
        (by decide)]; exact ha1
    · rw [rStore.frame_arr "raw.output"
        (by decide)]; exact ho
  have hMapτ : τ.arrs "unary.decoderOutput" =
      decoderOutputWords N M := by
    rw [rStore.frame_arr
      "unary.decoderOutput" (by decide)]
    simpa [κ, hArrθ] using hMapυ
  have hOriginalτ :
      τ.vars "unary.original.i" = i.val := by
    rw [rStore.frame_var "unary.original.i"
      (by decide),
      rDest.frame_var "unary.original.i"
        (by decide)]
    exact hOriginalθ
  exact ⟨τ,
    by simpa [emitCorrectedRawAppendGate]
      using rSource.seq
        (rLoad.seq (rTranslate.seq
          (rDest.seq rStore))),
    hRawτ, hMapτ, hPrefixτ,
    hOriginalτ,
    by rw [hinτ]; simp [κ, hinθ,
      hinυ, sourceState],
    by rw [houtτ]; simp [κ, houtθ,
      houtυ, sourceState]⟩

end StrongSpernerCorrectedRawAppendGateRAM
end FairDivision.FE.Hardness
