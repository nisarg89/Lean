import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerBoolBlockDescriptorStepRAM
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawGateLoadRAM
import Mathlib.Tactic

/-!
# One complete physical Boolean-block descriptor producer

This fixed program begins with only the four parsed source arrays,
represented input and previous-result wire maps, and the current
source/final gate indices. It loads the raw gate, prepares all roles,
selects the exact local macro record, and stores six final descriptor
cells.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBoolBlockDescriptorRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerRawDescriptorFinish
open StrongSpernerRawGateLoadRAM
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerBoolBlockDescriptorStepRAM
open StrongSpernerBoolBlockDecisionRAM

def emitBoolBlockDescriptor : Com :=
  .seq loadRawBooleanGate
    emitLoadedBoolBlockDescriptor

theorem emitBoolBlockDescriptor_spec
    {N M gates baseWires baseGates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (base : PureCircuit baseWires baseGates)
    (input : Fin (N * Nat.size M) → Fin baseWires)
    (zero one : Fin baseWires)
    (i : Fin gates) (slot : Fin 9)
    (hB : 9 < B)
    (hinputs : N * Nat.size M < B)
    (hgates : gates < B)
    (hwires : baseWires + gates * 9 < B)
    (houtputGates : baseGates + gates * 9 < B) :
    let D := boolBlockRawCircuit base C.circuit
      input zero one
    let j := boolBlockGateCode baseGates gates
      (.inr (i, slot))
    let inputWire : Fin (N * Nat.size M) →
      Fin (baseWires + gates * 9) :=
      fun a => boolBlockWireCode baseWires gates
        (.inl (input a))
    let previousWire : Fin gates →
      Fin (baseWires + gates * 9) :=
      boolBlockGateWire (baseWires := baseWires)
        C.circuit
    let zeroWire := boolBlockWireCode
      baseWires gates (.inl zero)
    let oneWire := boolBlockWireCode
      baseWires gates (.inl one)
    Spec B
      (fun σ =>
        RawSourceDescriptorArrays C σ ∧
        σ.vars "raw.gate.i" = i.val ∧
        σ.vars "source.gate.i" = j.val ∧
        σ.vars "block.baseWires" = baseWires ∧
        σ.vars "block.slot" = slot.val ∧
        σ.vars "block.zero" = zeroWire.val ∧
        σ.vars "block.one" = oneWire.val ∧
        σ.arrs "block.inputWire" =
          List.ofFn (fun a : Fin (N * Nat.size M) =>
            (inputWire a).val) ∧
        σ.arrs "block.previousWire" =
          List.ofFn (fun a : Fin gates =>
            (previousWire a).val) ∧
        DescriptorPrefixes D j.val σ)
      emitBoolBlockDescriptor
      (fun σ τ =>
        DescriptorPrefixes D (j.val + 1) τ ∧
        τ.vars "source.gate.i" = j.val ∧
        τ.vars "raw.gate.i" = i.val ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (9 + 67 + (4 * boolBlockDecision.height + 12) + 18) := by
  dsimp
  intro σ ⟨hraw, hsourceCursor, htarget,
    hbase, hslot, hzero, hone,
    hinputArr, hprevArr, hprefix⟩
  let D := boolBlockRawCircuit base C.circuit
    input zero one
  let j := boolBlockGateCode baseGates gates
    (.inr (i, slot))
  obtain ⟨υ, hrLoad, hgateυ,
    hrawυ, hinυ, houtυ⟩ :=
    (loadRawBooleanGate_spec C i
      (by omega) hinputs hgates) σ
      ⟨hraw, hsourceCursor⟩
  have htargetυ : υ.vars "source.gate.i" =
      j.val := by
    rw [hrLoad.frame_var "source.gate.i"
      (by decide)]
    exact htarget
  have hbaseυ : υ.vars "block.baseWires" =
      baseWires := by
    rw [hrLoad.frame_var "block.baseWires"
      (by decide)]
    exact hbase
  have hslotυ : υ.vars "block.slot" = slot.val := by
    rw [hrLoad.frame_var "block.slot"
      (by decide)]
    exact hslot
  have hzeroυ : υ.vars "block.zero" =
      (boolBlockWireCode baseWires gates
        (.inl zero)).val := by
    rw [hrLoad.frame_var "block.zero"
      (by decide)]
    exact hzero
  have honeυ : υ.vars "block.one" =
      (boolBlockWireCode baseWires gates
        (.inl one)).val := by
    rw [hrLoad.frame_var "block.one"
      (by decide)]
    exact hone
  have hinputArrυ : υ.arrs "block.inputWire" =
      List.ofFn (fun a : Fin (N * Nat.size M) =>
        (boolBlockWireCode baseWires gates
          (.inl (input a))).val) := by
    have harr := hrLoad.frame_arr
      "block.inputWire" (by decide)
    simpa [harr] using hinputArr
  have hprevArrυ : υ.arrs "block.previousWire" =
      List.ofFn (fun a : Fin gates =>
        (boolBlockGateWire
          (baseWires := baseWires)
          C.circuit a).val) := by
    have harr := hrLoad.frame_arr
      "block.previousWire" (by decide)
    simpa [harr] using hprevArr
  have hprefixυ : DescriptorPrefixes D j.val υ := by
    have harr := hrLoad.frame_arrs_eqOn (by decide)
    simpa [DescriptorPrefixes, harr] using hprefix
  obtain ⟨τ, hrEmit, hprefixτ,
    htargetτ, hsourceCursorτ,
    hinτ, houtτ⟩ :=
    (emitLoadedBoolBlockDescriptor_spec
      C base input zero one i slot
      hB hinputs hgates hwires houtputGates)
      υ ⟨hgateυ, htargetυ, hbaseυ,
        hslotυ, hzeroυ, honeυ,
        hinputArrυ, hprevArrυ,
        hprefixυ⟩
  exact ⟨τ,
    by
      have hclock : 9 + (67 + (4 * boolBlockDecision.height + 12) + 18) =
          76 + (4 * boolBlockDecision.height + 12) + 18 := by omega
      simpa only [emitBoolBlockDescriptor, hclock] using hrLoad.seq hrEmit,
    hprefixτ, htargetτ, hsourceCursorτ,
    hinτ.trans hinυ,
    houtτ.trans houtυ⟩

end StrongSpernerBoolBlockDescriptorRAM
end FairDivision.FE.Hardness
