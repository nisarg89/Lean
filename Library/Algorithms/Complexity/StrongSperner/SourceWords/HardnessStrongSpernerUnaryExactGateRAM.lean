import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryExactCountRAM
import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerDecoderBoolGateStoreRAM
import Mathlib.Tactic

/-!
# One physical exact-count gate in the full unary decoder bank

A fixed register writer selects the literal true, negation, or
conjunction case and the common three-column store inserts that
record at the represented gate address.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerUnaryExactGateRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerUnaryExactCountRAM
open StrongSpernerUnaryExactOutputNumericFields
open StrongSpernerDecoderBoolGateStoreRAM
open StrongSpernerGenericBoolGateMemory
open StrongSpernerUnaryGateNumeric

def emitUnaryExactGate : Com :=
  .seq prepareUnaryExactCount storeDecoderGateTriple

theorem emitUnaryExactGate_spec
    {M B : ℕ} (hM : 2 ≤ M)
    (count : Fin (M + 1)) (slot : Fin 2)
    (hB : 7 < B)
    (hInputB : M < B)
    (hGateB : unaryDecoderGates M < B)
    (hBaseB : M + 2 * ((M + 1) * M) < B)
    (hTwiceB : 2 * count.val < B)
    (hSumB : M + 2 * ((M + 1) * M) +
      2 * count.val < B)
    (hNextB : M + 2 * ((M + 1) * M) +
      2 * count.val + 3 < B)
    (hExactB : unaryDecoderThresholdGates M < B)
    (hExactArgB : unaryDecoderThresholdGates M +
      2 * count.val < B) :
    let Q := unaryDecoderCircuit M hM
    let j := unaryDecoderExactGate count slot
    Spec B
      (fun σ =>
        σ.vars "raw.gate.i" = j.val ∧
        σ.vars "unary.M" = M ∧
        σ.vars "unary.count" = count.val ∧
        σ.vars "unary.slot" = slot.val ∧
        σ.vars "unary.lastRowBase" =
          M + 2 * ((M + 1) * M) ∧
        σ.vars "unary.exactBase" =
          unaryDecoderThresholdGates M ∧
        DecoderBoolGatePrefixes Q j.val σ)
      emitUnaryExactGate
      (fun σ τ =>
        DecoderBoolGatePrefixes Q (j.val + 1) τ ∧
        τ.vars "raw.gate.i" = j.val ∧
        τ.vars "unary.count" = count.val ∧
        τ.vars "unary.slot" = slot.val ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      109 := by
  dsimp
  intro σ ⟨hcursorσ, hMσ, hcountσ,
    hslotσ, hbaseσ, hexactσ,
    hprefixσ⟩
  let Q := unaryDecoderCircuit M hM
  let j := unaryDecoderExactGate count slot
  obtain ⟨υ, hrPrep, htripleυ,
    hcountυ, hslotυ, harrυ,
    hinυ, houtυ⟩ :=
    (prepareUnaryExactCount_spec
      M count.val slot.val B
      (by omega) hInputB
      (by omega) (by omega)
      hBaseB hTwiceB hSumB hNextB
      hExactB hExactArgB)
      σ ⟨hMσ, hcountσ, hslotσ,
        hbaseσ, hexactσ⟩
  have hcursorυ : υ.vars "raw.gate.i" =
      j.val := by
    rw [hrPrep.frame_var "raw.gate.i"
      (by decide)]
    exact hcursorσ
  have hprefixυ : DecoderBoolGatePrefixes Q
      j.val υ := by
    rcases hprefixσ with ⟨hk, ha0, ha1⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [harrυ]; exact hk
    · rw [harrυ]; exact ha0
    · rw [harrυ]; exact ha1
  have hsemantic :=
    unaryDecoderExactGate_triple hM count slot
  have hregisters : GenericBoolGateRegisters
      Q j υ := by
    refine ⟨hcursorυ, ?_, ?_, ?_⟩
    · exact (congrArg (fun x => x.1)
        htripleυ).trans
        (congrArg (fun x => x.1)
          hsemantic).symm
    · exact (congrArg (fun x => x.2.1)
        htripleυ).trans
        (congrArg (fun x => x.2.1)
          hsemantic).symm
    · exact (congrArg (fun x => x.2.2)
        htripleυ).trans
        (congrArg (fun x => x.2.2)
          hsemantic).symm
  obtain ⟨τ, hrStore, hprefixτ,
    _, hinτ, houtτ⟩ :=
    (storeDecoderBoolGateTriple_spec
      Q j hB hInputB hGateB)
      υ ⟨hregisters, hprefixυ⟩
  have hcursorτ : τ.vars "raw.gate.i" =
      j.val := by
    rw [hrStore.frame_var "raw.gate.i"
      (by decide)]
    exact hcursorυ
  have hcountτ : τ.vars "unary.count" =
      count.val := by
    rw [hrStore.frame_var "unary.count"
      (by decide)]
    exact hcountυ
  have hslotτ : τ.vars "unary.slot" =
      slot.val := by
    rw [hrStore.frame_var "unary.slot"
      (by decide)]
    exact hslotυ
  exact ⟨τ,
    by simpa [emitUnaryExactGate] using
      hrPrep.seq hrStore,
    hprefixτ, hcursorτ, hcountτ,
    hslotτ, by rw [hinτ, hinυ],
    by rw [houtτ, houtυ]⟩

end StrongSpernerUnaryExactGateRAM
end FairDivision.FE.Hardness
