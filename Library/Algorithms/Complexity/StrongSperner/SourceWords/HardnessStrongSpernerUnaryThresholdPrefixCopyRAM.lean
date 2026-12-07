import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryThresholdEmbeddingFields
import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerLabelBoolGateLoadRAM
import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerDecoderBoolGateStoreRAM
import Mathlib.Tactic

/-!
# One physical threshold-prefix gate copy into the decoder bank

The standalone threshold table is read from the immutable label bank
and written at the identical numeric address in the longer decoder
bank.  No gate-reference arithmetic is needed: prefix embedding
preserves ordinal values.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerUnaryThresholdPrefixCopyRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerUnaryThresholdEmbeddingFields
open StrongSpernerUnaryGateNumeric
open StrongSpernerLabelBoolGateLoadRAM
open StrongSpernerDecoderBoolGateStoreRAM
open StrongSpernerGenericBoolGateMemory

def copyUnaryThresholdPrefixGate : Com :=
  .seq loadLabelBooleanGate storeDecoderGateTriple

theorem copyUnaryThresholdPrefixGate_spec
    {M B : ℕ} (hM : 2 ≤ M)
    (i : Fin (unaryDecoderThresholdGates M))
    (hB : 7 < B)
    (hInputB : M < B)
    (hThresholdB :
      unaryDecoderThresholdGates M < B)
    (hDecoderB : unaryDecoderGates M < B) :
    let T := unaryThresholdCircuit M
    let Q := unaryDecoderCircuit M hM
    Spec B
      (fun σ =>
        LabelBoolGateArrays T σ ∧
        σ.vars "parallel.gate.i" = i.val ∧
        σ.vars "raw.gate.i" = i.val ∧
        DecoderBoolGatePrefixes Q i.val σ)
      copyUnaryThresholdPrefixGate
      (fun σ τ =>
        LabelBoolGateArrays T τ ∧
        DecoderBoolGatePrefixes Q (i.val + 1) τ ∧
        τ.vars "raw.gate.i" = i.val ∧
        τ.vars "parallel.gate.i" = i.val ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      18 := by
  dsimp
  intro σ ⟨hLabelσ, hParallelσ,
    hCursorσ, hPrefixσ⟩
  let T := unaryThresholdCircuit M
  let Q := unaryDecoderCircuit M hM
  obtain ⟨υ, rLoad, hRegistersυ,
    hLabelυ, hinυ, houtυ⟩ :=
    (loadLabelBoolGate_spec T i
      hB hInputB hThresholdB)
      σ ⟨hLabelσ, hParallelσ⟩
  have hCursorυ : υ.vars "raw.gate.i" =
      i.val := by
    rw [rLoad.frame_var "raw.gate.i"
      (by decide)]
    exact hCursorσ
  have hPrefixυ : DecoderBoolGatePrefixes Q
      i.val υ := by
    rcases hPrefixσ with ⟨hk, ha0, ha1⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [rLoad.frame_arr "decoder.kind"
        (by decide)]
      exact hk
    · rw [rLoad.frame_arr "decoder.arg0"
        (by decide)]
      exact ha0
    · rw [rLoad.frame_arr "decoder.arg1"
        (by decide)]
      exact ha1
  have hFields :=
    unaryDecoderThreshold_fields hM i
  let j := unaryDecoderThresholdGate i
  have hRegistersQ : GenericBoolGateRegisters
      Q j υ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [j,
        unaryDecoderThresholdGate_numeric]
        using hCursorυ
    · exact hRegistersυ.2.1.trans
        (congrArg (fun x => x.1)
          hFields).symm
    · exact hRegistersυ.2.2.1.trans
        (congrArg (fun x => x.2.1)
          hFields).symm
    · exact hRegistersυ.2.2.2.trans
        (congrArg (fun x => x.2.2)
          hFields).symm
  obtain ⟨τ, rStore, hPrefixτ,
    _, hinτ, houtτ⟩ :=
    (storeDecoderBoolGateTriple_spec
      Q j hB hInputB hDecoderB)
      υ ⟨hRegistersQ,
        by simpa [j,
          unaryDecoderThresholdGate_numeric]
          using hPrefixυ⟩
  have hLabelτ : LabelBoolGateArrays T τ := by
    rcases hLabelυ with ⟨hk, ha0, ha1⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [rStore.frame_arr "label.kind"
        (by decide)]
      exact hk
    · rw [rStore.frame_arr "label.arg0"
        (by decide)]
      exact ha0
    · rw [rStore.frame_arr "label.arg1"
        (by decide)]
      exact ha1
  have hCursorτ : τ.vars "raw.gate.i" =
      i.val := by
    rw [rStore.frame_var "raw.gate.i"
      (by decide)]
    exact hCursorυ
  have hParallelτ :
      τ.vars "parallel.gate.i" = i.val := by
    rw [rStore.frame_var "parallel.gate.i"
      (by decide),
      rLoad.frame_var "parallel.gate.i"
        (by decide)]
    exact hParallelσ
  exact ⟨τ,
    by simpa [copyUnaryThresholdPrefixGate]
      using rLoad.seq rStore,
    hLabelτ,
    by simpa [j,
      unaryDecoderThresholdGate_numeric]
      using hPrefixτ,
    hCursorτ, hParallelτ,
    by rw [hinτ, hinυ],
    by rw [houtτ, houtυ]⟩

end StrongSpernerUnaryThresholdPrefixCopyRAM
end FairDivision.FE.Hardness
