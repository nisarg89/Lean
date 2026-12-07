import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerGenericBoolBlockResultTableRAM
import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerGenericBoolBlockTableRAM
import Mathlib.Tactic

/-!
# Fixed physical two-pass Boolean block producer

The first pass fills the kind-dependent previous-result map. The
second pass emits all nine Pure-Circuit descriptors per Boolean gate.
Both passes use fixed commands and indexed arrays. This theorem is
parametric in the represented Boolean circuit so the paper's corrected
parallel circuit is a direct instance.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerGenericBoolBlockPipelineRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerGenericBoolGateMemory
open StrongSpernerGenericBoolBlockResultAddressRAM
open StrongSpernerGenericBoolBlockResultTableRAM
open StrongSpernerGenericBoolBlockTableRAM
open StrongSpernerBoolBlockResultTableRAM
open StrongSpernerBoolBlockTableRAM
open StrongSpernerBoolBlockSlotsRAM
open StrongSpernerBoolResultSlotRAM
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerGateDescriptorRAM

def produceGenericBoolBlockDescriptors : Com :=
  .seq producePreviousWireTable
    emitAllBoolBlockDescriptors

theorem produceGenericBoolBlockDescriptors_spec
    {inputs outputs gates baseWires baseGates B : ℕ}
    (Q : FairDivision.FE.BoolCircuit inputs outputs gates)
    (base : PureCircuit baseWires baseGates)
    (input : Fin inputs → Fin baseWires)
    (zero one : Fin baseWires)
    (hB : 9 < B)
    (hinputs : inputs < B)
    (hgates : gates < B)
    (hwhole : baseWires + 9 * gates + 8 < B)
    (hwires : baseWires + gates * 9 < B)
    (houtputGates : baseGates + gates * 9 < B) :
    let D := boolBlockRawCircuit base Q input zero one
    Spec B
      (fun σ =>
        GenericBoolGateArrays Q σ ∧
        σ.vars "raw.gate.count" = gates ∧
        σ.vars "block.baseWires" = baseWires ∧
        (σ.arrs "block.previousWire").length = gates ∧
        σ.vars "source.gate.i" = baseGates ∧
        DescriptorPrefixes D baseGates σ ∧
        σ.vars "block.zero" =
          (boolBlockWireCode baseWires gates
            (.inl zero)).val ∧
        σ.vars "block.one" =
          (boolBlockWireCode baseWires gates
            (.inl one)).val ∧
        σ.arrs "block.inputWire" =
          List.ofFn (fun a : Fin inputs =>
            (boolBlockWireCode baseWires gates
              (.inl (input a))).val) ∧
        σ.vars "block.slot.count" = 9)
      produceGenericBoolBlockDescriptors
      (fun σ τ =>
        GateDescriptorArrays D τ ∧
        τ.vars "source.gate.i" =
          baseGates + gates * 9 ∧
        τ.vars "raw.gate.i" = gates ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (((9 + 6 +
          (4 * resultSlotDecision.height + 2) + 7 + 8)
          * gates + 6) +
        ((((boolBlockGateBudget + 12) * 9 + 6)
          + 8) * gates + 6)) := by
  dsimp
  intro σ ⟨hQσ, hcountσ, hbaseσ,
    hprevLenσ, htargetσ, hprefixσ,
    hzeroσ, honeσ, hinputσ, hslotσ⟩
  let D := boolBlockRawCircuit base Q input zero one
  obtain ⟨υ, hrPrev, hQυ,
    hprevυ, _, hinυ, houtυ⟩ :=
    (produceGenericPreviousWireTable_spec Q
      baseWires hB hinputs hgates hwhole)
      σ ⟨hQσ, hcountσ, hbaseσ,
        hprevLenσ⟩
  have hcountυ : υ.vars "raw.gate.count" =
      gates := by
    rw [hrPrev.frame_var "raw.gate.count"
      (by decide)]
    exact hcountσ
  have hbaseυ : υ.vars "block.baseWires" =
      baseWires := by
    rw [hrPrev.frame_var "block.baseWires"
      (by decide)]
    exact hbaseσ
  have htargetυ : υ.vars "source.gate.i" =
      baseGates := by
    rw [hrPrev.frame_var "source.gate.i"
      (by decide)]
    exact htargetσ
  have hprefixυ : DescriptorPrefixes D
      baseGates υ := by
    intro f
    have harr := hrPrev.frame_arr f.arrayName (by cases f <;> decide)
    rw [harr]
    exact hprefixσ f
  have hzeroυ : υ.vars "block.zero" =
      (boolBlockWireCode baseWires gates
        (.inl zero)).val := by
    rw [hrPrev.frame_var "block.zero"
      (by decide)]
    exact hzeroσ
  have honeυ : υ.vars "block.one" =
      (boolBlockWireCode baseWires gates
        (.inl one)).val := by
    rw [hrPrev.frame_var "block.one"
      (by decide)]
    exact honeσ
  have hinputυ : υ.arrs "block.inputWire" =
      List.ofFn (fun a : Fin inputs =>
        (boolBlockWireCode baseWires gates
          (.inl (input a))).val) := by
    rw [hrPrev.frame_arr "block.inputWire"
      (by decide)]
    exact hinputσ
  have hslotυ : υ.vars "block.slot.count" =
      9 := by
    rw [hrPrev.frame_var "block.slot.count"
      (by decide)]
    exact hslotσ
  have hpreviousTyped :
      υ.arrs "block.previousWire" =
        List.ofFn (fun a : Fin gates =>
          (boolBlockGateWire
            (baseWires := baseWires) Q a).val) := by
    rw [hprevυ]
    exact genericPreviousWireWords_eq_typed Q baseWires
  obtain ⟨τ, hrDescriptors,
    hDτ, htargetτ, hcursorτ,
    hinτ, houtτ⟩ :=
    (emitAllGenericBoolBlockDescriptors_spec
      Q base input zero one hB hinputs hgates
      hwires houtputGates) υ
      ⟨hQυ, hcountυ, htargetυ,
        hprefixυ, hbaseυ, hzeroυ,
        honeυ, hinputυ, hpreviousTyped,
        hslotυ⟩
  refine ⟨τ, ?_, hDτ, htargetτ,
    hcursorτ, ?_, ?_⟩
  · simpa [produceGenericBoolBlockDescriptors]
      using hrPrev.seq hrDescriptors
  · exact hinτ.trans hinυ
  · exact houtτ.trans houtυ

end StrongSpernerGenericBoolBlockPipelineRAM
end FairDivision.FE.Hardness
