import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerGenericBoolGateLoadRAM
import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerGenericBoolBlockResultAddressRAM
import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerBoolBlockResultStepRAM
import Mathlib.Tactic

/-!
# One generic previous-result wire cell

The fixed command reloads a represented Boolean record, computes its
nine-wire block base and kind-dependent result slot, then stores the
address.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerGenericBoolBlockResultStepRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerRawGateArraysRAM
open StrongSpernerGenericBoolGateMemory
open StrongSpernerGenericBoolGateLoadRAM
open StrongSpernerRawGateLoadRAM
open StrongSpernerBoolBlockBaseRAM
open StrongSpernerBoolBlockNumericAddresses
open StrongSpernerBoolResultSlotRAM
open StrongSpernerGenericBoolBlockResultAddressRAM
open StrongSpernerBoolBlockResultAddressRAM
open StrongSpernerBoolBlockResultStepRAM
open MarketTagArrayPrefix

theorem produceGenericPreviousWireCell_spec
    {inputs outputs gates B : ℕ}
    (Q : FairDivision.FE.BoolCircuit inputs outputs gates)
    (baseWires : ℕ) (i : Fin gates)
    (hB : 9 < B)
    (hinputs : inputs < B)
    (hgates : gates < B)
    (hwhole : baseWires + 9 * i.val + 8 < B) :
    Spec B
      (fun σ =>
        GenericBoolGateArrays Q σ ∧
        σ.vars "raw.gate.i" = i.val ∧
        σ.vars "block.baseWires" = baseWires ∧
        PrefixFilled (genericPreviousWireWords Q baseWires)
          (σ.arrs "block.previousWire") i.val)
      producePreviousWireCell
      (fun σ τ =>
        GenericBoolGateArrays Q τ ∧
        τ.vars "raw.gate.i" = i.val ∧
        PrefixFilled (genericPreviousWireWords Q baseWires)
          (τ.arrs "block.previousWire")
            (i.val + 1) ∧
        τ.vars "block.baseWires" = baseWires ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (9 + 6 +
        (4 * resultSlotDecision.height + 2) + 7) := by
  intro σ ⟨hrawσ, hcursorσ,
    hbaseσ, hprefixσ⟩
  obtain ⟨υ, hrLoad, hregistersυ,
    hrawυ, hinυ, houtυ⟩ :=
    (loadGenericBoolGate_spec Q i
      (by omega) hinputs hgates) σ
      ⟨hrawσ, hcursorσ⟩
  have hbaseυ : υ.vars "block.baseWires" =
      baseWires := by
    rw [hrLoad.frame_var "block.baseWires"
      (by decide)]
    exact hbaseσ
  have hprefixυ :
      PrefixFilled (genericPreviousWireWords Q baseWires)
        (υ.arrs "block.previousWire") i.val := by
    have harr := hrLoad.frame_arr
      "block.previousWire" (by decide)
    simpa [harr] using hprefixσ
  obtain ⟨θ, hrBase, hblockBaseθ,
    hbaseθ, hcursorθ, harrθ,
    hinBaseθ, houtBaseθ⟩ :=
    (prepareBoolBlockBase_spec B baseWires
      i.val hB hwhole) υ
      ⟨hbaseυ, hregistersυ.1⟩
  have hkindθ : θ.vars "source.kind" =
      boolKind (Q.gate i) := by
    rw [hrBase.frame_var "source.kind"
      (by decide)]
    exact hregistersυ.2.1
  have hprefixθ :
      PrefixFilled (genericPreviousWireWords Q baseWires)
        (θ.arrs "block.previousWire") i.val := by
    simpa [harrθ] using hprefixυ
  obtain ⟨lambdaState, hrSlot, hslotAfter,
    hkindAfter, harrAfter, hinAfter, houtAfter⟩ :=
    (prepareResultSlot_spec B
      (boolKind (Q.gate i)) hB
      (boolKind_lt_seven _)) θ hkindθ
  have hbaseAfter : lambdaState.vars "block.base" =
      baseWires + 9 * i.val := by
    rw [hrSlot.frame_var "block.base" (by decide)]
    exact hblockBaseθ
  have hcursorAfter : lambdaState.vars "raw.gate.i" = i.val := by
    rw [hrSlot.frame_var "raw.gate.i"
      (by decide)]
    exact hcursorθ
  have hbaseWiresAfter : lambdaState.vars "block.baseWires" =
      baseWires := by
    rw [hrSlot.frame_var "block.baseWires"
      (by decide)]
    exact hbaseθ
  have hprefixAfter :
      PrefixFilled (genericPreviousWireWords Q baseWires)
        (lambdaState.arrs "block.previousWire") i.val := by
    simpa [harrAfter] using hprefixθ
  have haddressB :
      baseWires + 9 * i.val +
        resultSlot (boolKind (Q.gate i))
          < B := by
    have hs := resultSlot_lt_nine
      (boolKind (Q.gate i))
    omega
  obtain ⟨τ, hrStore, hprefixτ,
    hcursorτ, hinτ, houtτ⟩ :=
    (storeGenericResultAddress_spec Q baseWires i
      hgates haddressB) lambdaState
      ⟨hcursorAfter, hbaseAfter, hslotAfter,
        hprefixAfter⟩
  have hrawτ : GenericBoolGateArrays Q τ := by
    rcases hrawυ with ⟨hk, ha0, ha1⟩
    have hrawAfter : GenericBoolGateArrays Q lambdaState := by
      simpa [GenericBoolGateArrays,
        harrAfter, harrθ] using
        (show GenericBoolGateArrays Q υ
          from ⟨hk, ha0, ha1⟩)
    rcases hrawAfter with ⟨hkAfter, ha0After, ha1After⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hrStore.frame_arr "raw.kind" (by decide)]
      exact hkAfter
    · rw [hrStore.frame_arr "raw.arg0" (by decide)]
      exact ha0After
    · rw [hrStore.frame_arr "raw.arg1" (by decide)]
      exact ha1After
  have hbaseWiresτ : τ.vars "block.baseWires" =
      baseWires := by
    rw [hrStore.frame_var "block.baseWires"
      (by decide)]
    exact hbaseWiresAfter
  refine ⟨τ, ?_, hrawτ, hcursorτ,
    hprefixτ, hbaseWiresτ, ?_, ?_⟩
  · unfold producePreviousWireCell
    exact (hrLoad.seq (hrBase.seq (hrSlot.seq hrStore))).mono (by omega)
  · rw [hinτ, hinAfter, hinBaseθ, hinυ]
  · rw [houtτ, houtAfter, houtBaseθ, houtυ]

end StrongSpernerGenericBoolBlockResultStepRAM
end FairDivision.FE.Hardness
