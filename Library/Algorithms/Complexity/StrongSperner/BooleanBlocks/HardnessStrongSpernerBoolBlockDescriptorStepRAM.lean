import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerBoolBlockRolesRAM
import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerBoolBlockDecisionCorrect
import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerDescriptorCellStoreRAM
import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerBoolBlockNumericAddresses
import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitBoolBlockArray
import Mathlib.Tactic

/-!
# Physical descriptor production for one Boolean-macro gate

Starting from one loaded raw source gate and represented input/earlier
result wire maps, this fixed RAM program prepares wire roles, selects
the exact one of 63 local NOT/NOR records, and stores its six fields at
the expanded Pure-Circuit gate address.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBoolBlockDescriptorStepRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerRawGateArraysRAM
open StrongSpernerBoolBlockRolesRAM
open StrongSpernerBoolBlockDecisionRAM
open StrongSpernerBoolBlockDecisionCorrect
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerBoolBlockNumericAddresses

def emitLoadedBoolBlockDescriptor : Com :=
  .seq prepareBoolBlockRoles
    (.seq boolBlockDecision.compile
      storePreparedDescriptor)

theorem emitLoadedBoolBlockDescriptor_spec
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
        RawGateRegisters C i σ ∧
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
      emitLoadedBoolBlockDescriptor
      (fun σ τ =>
        DescriptorPrefixes D (j.val + 1) τ ∧
        τ.vars "source.gate.i" = j.val ∧
        τ.vars "raw.gate.i" = i.val ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (67 + (4 * boolBlockDecision.height + 12) + 18) := by
  dsimp
  intro σ ⟨hraw, htarget, hbase,
    hslot, hzero, hone, hinputArr,
    hprevArr, hprefix⟩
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
  let out : Fin 9 → Fin (baseWires + gates * 9) :=
    fun s => boolBlockWireCode baseWires gates
      (.inr (i, s))
  have houtAddress : ∀ s : Fin 9,
      (out s).val =
        baseWires + 9 * i.val + s.val := by
    intro s
    exact boolBlockWireCode_right_val
      baseWires gates i s
  obtain ⟨υ, hrRoles, hrolesυ, hrawCursorυ,
    harrυ, hinυ, houtυ⟩ :=
    (prepareBoolBlockRoles_spec
      (C.circuit.gate i) inputWire previousWire
      zeroWire oneWire out i slot baseWires
      hB hinputs hgates hwires houtAddress)
      σ ⟨hraw.1, hbase, hslot,
        hraw.2.1, hraw.2.2.1,
        hraw.2.2.2, hzero, hone,
        hinputArr, hprevArr⟩
  have htargetυ : υ.vars "source.gate.i" =
      j.val := by
    rw [hrRoles.frame_var "source.gate.i"
      (by decide)]
    exact htarget
  have hprefixυ : DescriptorPrefixes D j.val υ := by
    simpa [DescriptorPrefixes, harrυ] using hprefix
  obtain ⟨θ, hrChoose, hreadyθ,
    harrθ, hinθ, houtθ⟩ :=
    (boolBlockDecision_prepares_gate
      (C.circuit.gate i) inputWire previousWire
      zeroWire oneWire out slot hB hwires)
      υ hrolesυ
  have htargetθ : θ.vars "source.gate.i" =
      j.val := by
    rw [hrChoose.frame_var "source.gate.i"
      (by decide)]
    exact htargetυ
  have hprefixθ : DescriptorPrefixes D j.val θ := by
    simpa [DescriptorPrefixes, harrθ] using hprefixυ
  have hDgate : D.gate j =
      boolGateBlock (C.circuit.gate i)
        inputWire previousWire
        zeroWire oneWire out slot := by
    exact boolBlockRawCircuit_block_gate
      base C.circuit input zero one i slot
  have hreadyD : DescriptorRegisters
      (D.gate j) θ := by
    rw [hDgate]
    exact hreadyθ
  obtain ⟨τ, hrStore, hprefixτ,
    htargetτ, hinτ, houtτ⟩ :=
    (storePreparedDescriptor_spec D j
      (by omega) hwires houtputGates) θ
      ⟨htargetθ, hreadyD, hprefixθ⟩
  have hrawCursorτ : τ.vars "raw.gate.i" =
      i.val := by
    rw [hrStore.frame_var "raw.gate.i"
      (by decide),
      hrChoose.frame_var "raw.gate.i"
        (by decide)]
    exact hrawCursorυ
  refine ⟨τ, ?_, hprefixτ,
    htargetτ, hrawCursorτ, ?_, ?_⟩
  · simpa [emitLoadedBoolBlockDescriptor, Nat.add_assoc] using
      hrRoles.seq (hrChoose.seq hrStore)
  · rw [hinτ, hinθ, hinυ]
  · rw [houtτ, houtθ, houtυ]

end StrongSpernerBoolBlockDescriptorStepRAM
end FairDivision.FE.Hardness
