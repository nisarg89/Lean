import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerBoolBlockOutputsRAM
import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerBoolBlockPreviousCanonicalRAM
import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerBoolBlockInputRoleRAM
import Mathlib.Tactic

/-!
# Complete physical wire-role preparation for one Boolean macro slot

From one parsed raw gate row and two represented wire maps, this
single fixed RAM command prepares all roles consumed by the 7×9
descriptor decision tree.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBoolBlockRolesRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerRawGateArraysRAM
open StrongSpernerBoolBlockDecisionCorrect
open StrongSpernerBoolBlockLeafRAM
open StrongSpernerBoolBlockOutputsRAM
open StrongSpernerBoolBlockOutRolesRAM
open StrongSpernerBoolBlockInputRoleRAM
open StrongSpernerBoolBlockPreviousCanonicalRAM

def prepareBoolBlockRoles : Com :=
  .seq prepareBoolBlockOutputs
    (.seq prepareBoolBlockInputRole
      (.seq prepareBoolBlockPrev0
        prepareBoolBlockPrev1))

theorem prepareBoolBlockRoles_spec
    {inputs gates wires B : ℕ}
    (g : FairDivision.FE.BoolGate inputs gates)
    (input : Fin inputs → Fin wires)
    (previous : Fin gates → Fin wires)
    (zero one : Fin wires)
    (out : Fin 9 → Fin wires)
    (sourceGate : Fin gates) (slot : Fin 9)
    (baseWires : ℕ)
    (hB : 9 < B)
    (hinputs : inputs < B)
    (hgates : gates < B)
    (hwires : wires < B)
    (houtAddress : ∀ s : Fin 9,
      (out s).val =
        baseWires + 9 * sourceGate.val + s.val) :
    Spec B
      (fun σ =>
        σ.vars "raw.gate.i" = sourceGate.val ∧
        σ.vars "block.baseWires" = baseWires ∧
        σ.vars "block.slot" = slot.val ∧
        σ.vars "source.kind" = boolKind g ∧
        σ.vars "source.arg0" =
          boolFirstOperand g ∧
        σ.vars "source.arg1" =
          boolSecondOperand g ∧
        σ.vars "block.zero" = zero.val ∧
        σ.vars "block.one" = one.val ∧
        σ.arrs "block.inputWire" =
          List.ofFn (fun i : Fin inputs =>
            (input i).val) ∧
        σ.arrs "block.previousWire" =
          List.ofFn (fun i : Fin gates =>
            (previous i).val))
      prepareBoolBlockRoles
      (fun σ τ =>
        BlockWireRegisters g input previous
          zero one out slot τ ∧
        τ.vars "raw.gate.i" = sourceGate.val ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      67 := by
  intro σ ⟨hgateσ, hbaseσ, hslotσ,
    hkindσ, harg0σ, harg1σ,
    hzeroσ, honeσ, hinputArrσ,
    hprevArrσ⟩
  have hwhole : baseWires +
      9 * sourceGate.val + 8 < B := by
    have hlast : (out 8).val < B := (out 8).isLt.trans hwires
    rw [houtAddress 8] at hlast
    simpa using hlast
  obtain ⟨υ, hrOutputs, hbaseυ,
    houtRolesυ, houtυ,
    hbaseWiresυ, hgateυ, hslotυ,
    harrυ, hinυ, houtTapeυ⟩ :=
    (prepareBoolBlockOutputs_spec B baseWires
      sourceGate.val slot.val hB slot.isLt
      hwhole) σ
      ⟨hbaseσ, hgateσ, hslotσ⟩
  have hkindυ : υ.vars "source.kind" =
      boolKind g := by
    rw [hrOutputs.frame_var "source.kind"
      (by decide)]
    exact hkindσ
  have harg0υ : υ.vars "source.arg0" =
      boolFirstOperand g := by
    rw [hrOutputs.frame_var "source.arg0"
      (by decide)]
    exact harg0σ
  have harg1υ : υ.vars "source.arg1" =
      boolSecondOperand g := by
    rw [hrOutputs.frame_var "source.arg1"
      (by decide)]
    exact harg1σ
  have hzeroυ : υ.vars "block.zero" =
      zero.val := by
    rw [hrOutputs.frame_var "block.zero"
      (by decide)]
    exact hzeroσ
  have honeυ : υ.vars "block.one" =
      one.val := by
    rw [hrOutputs.frame_var "block.one"
      (by decide)]
    exact honeσ
  have hinputArrυ : υ.arrs "block.inputWire" =
      List.ofFn (fun i : Fin inputs =>
        (input i).val) := by
    rw [harrυ]
    exact hinputArrσ
  have hprevArrυ : υ.arrs "block.previousWire" =
      List.ofFn (fun i : Fin gates =>
        (previous i).val) := by
    rw [harrυ]
    exact hprevArrσ
  obtain ⟨θ, hrInput, hinputθ,
    harrθ, hinθ, houtTapeθ⟩ :=
    (prepareBoolBlockInputRole_spec g input
      zero (by omega) hinputs hwires)
      υ ⟨hkindυ, harg0υ, hzeroυ,
        hinputArrυ⟩
  have hkindθ : θ.vars "source.kind" =
      boolKind g := by
    rw [hrInput.frame_var "source.kind"
      (by decide)]
    exact hkindυ
  have harg0θ : θ.vars "source.arg0" =
      boolFirstOperand g := by
    rw [hrInput.frame_var "source.arg0"
      (by decide)]
    exact harg0υ
  have harg1θ : θ.vars "source.arg1" =
      boolSecondOperand g := by
    rw [hrInput.frame_var "source.arg1"
      (by decide)]
    exact harg1υ
  have hzeroθ : θ.vars "block.zero" =
      zero.val := by
    rw [hrInput.frame_var "block.zero"
      (by decide)]
    exact hzeroυ
  have hprevArrθ : θ.arrs "block.previousWire" =
      List.ofFn (fun i : Fin gates =>
        (previous i).val) := by
    rw [harrθ]
    exact hprevArrυ
  obtain ⟨κ, hrPrev0, hprev0κ,
    hkindκ, hzeroκ, harrκ,
    hinκ, houtTapeκ⟩ :=
    (prepareBoolBlockPrev0_spec g previous
      zero (by omega) hgates hwires)
      θ ⟨hkindθ, harg0θ, hzeroθ,
        hprevArrθ⟩
  have harg1κ : κ.vars "source.arg1" =
      boolSecondOperand g := by
    rw [hrPrev0.frame_var "source.arg1"
      (by decide)]
    exact harg1θ
  have hprevArrκ : κ.arrs "block.previousWire" =
      List.ofFn (fun i : Fin gates =>
        (previous i).val) := by
    rw [harrκ]
    exact hprevArrθ
  obtain ⟨τ, hrPrev1, hprev1τ,
    hkindτ, hzeroτ, harrτ,
    hinτ, houtTapeτ⟩ :=
    (prepareBoolBlockPrev1_spec g previous
      zero (by omega) hgates hwires)
      κ ⟨hkindκ, harg1κ, hzeroκ,
        hprevArrκ⟩
  have hslotτ : τ.vars "block.slot" =
      slot.val := by
    rw [hrPrev1.frame_var "block.slot" (by decide),
      hrPrev0.frame_var "block.slot" (by decide),
      hrInput.frame_var "block.slot" (by decide)]
    exact hslotυ
  have hblockOutτ : τ.vars "block.out" =
      (out slot).val := by
    rw [hrPrev1.frame_var "block.out" (by decide),
      hrPrev0.frame_var "block.out" (by decide),
      hrInput.frame_var "block.out" (by decide),
      houtυ, houtAddress slot]
  have hinputτ : τ.vars "block.input" =
      (sourceInputWire g input zero).val := by
    rw [hrPrev1.frame_var "block.input"
        (by decide),
      hrPrev0.frame_var "block.input"
        (by decide)]
    exact hinputθ
  have hprev0τ : τ.vars "block.prev0" =
      (sourcePrev0Wire g previous zero).val := by
    rw [hrPrev1.frame_var "block.prev0"
      (by decide)]
    exact hprev0κ
  have honeτ : τ.vars "block.one" =
      one.val := by
    rw [hrPrev1.frame_var "block.one" (by decide),
      hrPrev0.frame_var "block.one" (by decide),
      hrInput.frame_var "block.one" (by decide),
      hrOutputs.frame_var "block.one" (by decide)]
    exact honeσ
  have houtRoleτ (s : Fin 9) :
      τ.vars (outRole s).name = (out s).val := by
    rw [hrPrev1.frame_var (outRole s).name
        (by fin_cases s <;> decide),
      hrPrev0.frame_var (outRole s).name
        (by fin_cases s <;> decide),
      hrInput.frame_var (outRole s).name
        (by fin_cases s <;> decide),
      houtRolesυ s, houtAddress s]
  have hgateτ : τ.vars "raw.gate.i" =
      sourceGate.val := by
    rw [hrPrev1.frame_var "raw.gate.i"
        (by decide),
      hrPrev0.frame_var "raw.gate.i"
        (by decide),
      hrInput.frame_var "raw.gate.i"
        (by decide)]
    exact hgateυ
  have hrolesτ : BlockWireRegisters g input previous
      zero one out slot τ := by
    refine ⟨hkindτ, hslotτ, hblockOutτ, ?_⟩
    intro r
    cases r with
    | input => exact hinputτ
    | prev0 => exact hprev0τ
    | prev1 => exact hprev1τ
    | zero => exact hzeroτ
    | one => exact honeτ
    | out0 => exact houtRoleτ 0
    | out1 => exact houtRoleτ 1
    | out2 => exact houtRoleτ 2
    | out3 => exact houtRoleτ 3
    | out4 => exact houtRoleτ 4
    | out5 => exact houtRoleτ 5
    | out6 => exact houtRoleτ 6
    | out7 => exact houtRoleτ 7
    | out8 => exact houtRoleτ 8
  refine ⟨τ, ?_, hrolesτ,
    hgateτ, ?_, ?_, ?_⟩
  · simpa [prepareBoolBlockRoles] using
      hrOutputs.seq (hrInput.seq
        (hrPrev0.seq hrPrev1))
  · rw [harrτ, harrκ, harrθ, harrυ]
  · rw [hinτ, hinκ, hinθ, hinυ]
  · rw [houtTapeτ, houtTapeκ,
      houtTapeθ, houtTapeυ]

end StrongSpernerBoolBlockRolesRAM
end FairDivision.FE.Hardness
