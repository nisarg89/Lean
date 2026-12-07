import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerGenericBoolBlockPipelineRAM
import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerCircuitWordWriterRAM
import Mathlib.Tactic

/-!
# Output word after the generic physical Boolean-block producer

The fixed two-pass descriptor producer is followed by the already
shared six-field Pure-Circuit word writer. This is the complete word
endpoint for a represented base prefix plus a represented Boolean
gate bank. The paper's sorter and feedback extensions follow later.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerGenericBoolBlockWordRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerGenericBoolGateMemory
open StrongSpernerGenericBoolBlockPipelineRAM
open StrongSpernerBoolBlockResultTableRAM
open StrongSpernerBoolBlockTableRAM
open StrongSpernerBoolBlockSlotsRAM
open StrongSpernerBoolResultSlotRAM
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerCircuitWordWriterRAM
open StrongSpernerGateWordWriterRAM
open LiteralBitEmitterRAM

def produceAndWriteGenericBoolBlock : Com :=
  .seq produceGenericBoolBlockDescriptors
    emitPureCircuitWord

theorem produceAndWriteGenericBoolBlock_spec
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
        σ.vars "block.slot.count" = 9 ∧
        σ.vars "source.wires" =
          baseWires + gates * 9 ∧
        σ.vars "source.gates" =
          baseGates + gates * 9 ∧
        σ.vars "source.gate.count" =
          baseGates + gates * 9)
      produceAndWriteGenericBoolBlock
      (fun σ τ =>
        τ.out = σ.out ++
          bitWords (pureCircuitBits D))
      ((((9 + 6 +
          (4 * resultSlotDecision.height + 2) + 7 + 8)
          * gates + 6) +
        ((((boolBlockGateBudget + 12) * 9 + 6)
          + 8) * gates + 6)) +
        ((40 * (baseWires + gates * 9).size + 24) +
          (40 * (baseGates + gates * 9).size + 24) +
          ((26 + gateWriterBudget
            (baseWires + gates * 9)) *
            (baseGates + gates * 9) + 6))) := by
  dsimp
  intro σ ⟨hQσ, hcountσ, hbaseσ,
    hprevLenσ, htargetσ, hprefixσ,
    hzeroσ, honeσ, hinputσ, hslotσ,
    hwiresσ, hgatesσ, hgateCountσ⟩
  let D := boolBlockRawCircuit base Q input zero one
  obtain ⟨υ, hrProduce, hDυ,
    _, _, hinυ, houtυ⟩ :=
    (produceGenericBoolBlockDescriptors_spec
      Q base input zero one hB hinputs hgates
      hwhole hwires houtputGates) σ
      ⟨hQσ, hcountσ, hbaseσ,
        hprevLenσ, htargetσ, hprefixσ,
        hzeroσ, honeσ, hinputσ, hslotσ⟩
  have hwiresυ : υ.vars "source.wires" =
      baseWires + gates * 9 := by
    rw [hrProduce.frame_var "source.wires"
      (by decide)]
    exact hwiresσ
  have hgatesυ : υ.vars "source.gates" =
      baseGates + gates * 9 := by
    rw [hrProduce.frame_var "source.gates"
      (by decide)]
    exact hgatesσ
  have hgateCountυ :
      υ.vars "source.gate.count" =
        baseGates + gates * 9 := by
    rw [hrProduce.frame_var "source.gate.count"
      (by decide)]
    exact hgateCountσ
  obtain ⟨τ, hrWrite, houtτ⟩ :=
    (emitPureCircuitWord_spec D
      (by omega) hwires houtputGates)
      υ ⟨hwiresυ, hgatesυ,
        hgateCountυ, hDυ⟩
  exact ⟨τ,
    by simpa [produceAndWriteGenericBoolBlock,
      Nat.add_assoc] using
        hrProduce.seq hrWrite,
    houtτ.trans (congrArg (fun w => w ++ bitWords (pureCircuitBits D)) houtυ)⟩

end StrongSpernerGenericBoolBlockWordRAM
end FairDivision.FE.Hardness
