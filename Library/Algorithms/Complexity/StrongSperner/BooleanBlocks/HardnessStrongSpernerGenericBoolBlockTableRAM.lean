import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerGenericBoolBlockSlotsRAM
import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerBoolBlockTableRAM
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Full nine-gate macro descriptor table for any represented circuit

This is the physical outer gate loop for the Boolean block stage. It
shares the same command as the original StrongSperner source circuit
and works for a represented corrected parallel circuit.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerGenericBoolBlockTableRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerGenericBoolGateMemory
open StrongSpernerGenericBoolBlockSlotsRAM
open StrongSpernerBoolBlockTableRAM
open StrongSpernerBoolBlockSlotsRAM
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerGateDescriptorRAM
open MarketTagArrayPrefix

def GenericBoolBlockTableInvariant
    {inputs outputs gates baseWires baseGates : ℕ}
    (Q : FairDivision.FE.BoolCircuit inputs outputs gates)
    (base : PureCircuit baseWires baseGates)
    (input : Fin (inputs) → Fin baseWires)
    (zero one : Fin baseWires)
    (initialIn initialOut : List ℕ)
    (ρ : Env) : Prop :=
  let D := boolBlockRawCircuit base Q
    input zero one
  GenericBoolGateArrays Q ρ ∧
  ρ.vars "raw.gate.i" ≤ gates ∧
  ρ.vars "raw.gate.count" = gates ∧
  ρ.vars "source.gate.i" =
    baseGates + 9 * ρ.vars "raw.gate.i" ∧
  DescriptorPrefixes D
    (baseGates + 9 * ρ.vars "raw.gate.i") ρ ∧
  ρ.vars "block.baseWires" = baseWires ∧
  ρ.vars "block.zero" =
    (boolBlockWireCode baseWires gates (.inl zero)).val ∧
  ρ.vars "block.one" =
    (boolBlockWireCode baseWires gates (.inl one)).val ∧
  ρ.arrs "block.inputWire" =
    List.ofFn (fun a : Fin (inputs) =>
      (boolBlockWireCode baseWires gates
        (.inl (input a))).val) ∧
  ρ.arrs "block.previousWire" =
    List.ofFn (fun a : Fin gates =>
      (boolBlockGateWire (baseWires := baseWires)
        Q a).val) ∧
  ρ.vars "block.slot.count" = 9 ∧
  ρ.inp = initialIn ∧ ρ.out = initialOut

theorem emitAllGenericBoolBlockDescriptors_spec
    {inputs outputs gates baseWires baseGates B : ℕ}
    (Q : FairDivision.FE.BoolCircuit inputs outputs gates)
    (base : PureCircuit baseWires baseGates)
    (input : Fin (inputs) → Fin baseWires)
    (zero one : Fin baseWires)
    (hB : 9 < B)
    (hinputs : inputs < B)
    (hgates : gates < B)
    (hwires : baseWires + gates * 9 < B)
    (houtputGates : baseGates + gates * 9 < B) :
    let D := boolBlockRawCircuit base Q
      input zero one
    Spec B
      (fun σ =>
        GenericBoolGateArrays Q σ ∧
        σ.vars "raw.gate.count" = gates ∧
        σ.vars "source.gate.i" = baseGates ∧
        DescriptorPrefixes D baseGates σ ∧
        σ.vars "block.baseWires" = baseWires ∧
        σ.vars "block.zero" =
          (boolBlockWireCode baseWires gates
            (.inl zero)).val ∧
        σ.vars "block.one" =
          (boolBlockWireCode baseWires gates
            (.inl one)).val ∧
        σ.arrs "block.inputWire" =
          List.ofFn (fun a : Fin (inputs) =>
            (boolBlockWireCode baseWires gates
              (.inl (input a))).val) ∧
        σ.arrs "block.previousWire" =
          List.ofFn (fun a : Fin gates =>
            (boolBlockGateWire (baseWires := baseWires)
              Q a).val) ∧
        σ.vars "block.slot.count" = 9)
      emitAllBoolBlockDescriptors
      (fun σ τ =>
        GateDescriptorArrays D τ ∧
        τ.vars "source.gate.i" =
          baseGates + gates * 9 ∧
        τ.vars "raw.gate.i" = gates ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((((boolBlockGateBudget + 12) * 9 + 6)
          + 8) * gates + 6) := by
  dsimp
  intro σ ⟨hrawσ, hcountσ, htargetσ,
    hprefixσ, hbaseσ, hzeroσ, honeσ,
    hinputArrσ, hprevArrσ, hslotCountσ⟩
  let D := boolBlockRawCircuit base Q
    input zero one
  let I := GenericBoolBlockTableInvariant Q base input
    zero one σ.inp σ.out
  let P := ((boolBlockGateBudget + 12) * 9 + 6) + 4
  have hstep : Spec B
      (fun ρ => I ρ ∧ ρ.vars "raw.gate.i" < gates)
      boolBlockTableBody
      (fun ρ θ => I θ ∧
        θ.vars "raw.gate.i" =
          ρ.vars "raw.gate.i" + 1) P := by
    intro ρ ⟨⟨hrawρ, hcursorLe,
      hcountρ, htargetρ, hprefixρ,
      hbaseρ, hzeroρ, honeρ,
      hinputArrρ, hprevArrρ,
      hslotCountρ, hinρ, houtρ⟩,
      hlt⟩
    let k := ρ.vars "raw.gate.i"
    let i : Fin gates := ⟨k, hlt⟩
    obtain ⟨υ, hrNine, hprefixυ,
      htargetυ, hcursorυ, hinυ,
      houtυ⟩ :=
      (emitNineGenericBoolBlockDescriptors_spec Q
        base input zero one i hB hinputs
        hgates hwires houtputGates)
        ρ ⟨hrawρ, rfl, hbaseρ,
          hzeroρ, honeρ, hinputArrρ,
          hprevArrρ, hslotCountρ,
          htargetρ, hprefixρ⟩
    have hkNextB : k + 1 < B := by omega
    have eidx :
        (Expr.var "raw.gate.i").evalB B υ =
          some k := by
      have hcursor : υ.vars "raw.gate.i" = k := hcursorυ
      rw [← hcursor]
      apply evalB_var
      rw [hcursor]
      exact hlt.trans hgates
    have eone : (Expr.lit 1).evalB B υ = some 1 :=
      evalB_lit (by omega)
    have enext :
        (Expr.add (.var "raw.gate.i")
          (.lit 1)).evalB B υ =
            some (k + 1) := by
      simpa only [Bop.apply_add] using
        (evalB_bin (op := .add) eidx eone
          (by simpa only [hcursorυ,
              Bop.apply_add] using hkNextB))
    let θ := υ.setVar "raw.gate.i" (k + 1)
    have hrInc : Run B
        (.assign "raw.gate.i"
          (.add (.var "raw.gate.i") (.lit 1)))
          υ θ 4 := by
      simpa [θ, Expr.size] using
        Run.assign enext
    have hrBoth := hrNine.seq hrInc
    have hrawθ : GenericBoolGateArrays Q θ := by
      rcases hrawρ with ⟨hk, ha0, ha1⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [hrBoth.frame_arr "raw.kind" (by decide)]
        exact hk
      · rw [hrBoth.frame_arr "raw.arg0" (by decide)]
        exact ha0
      · rw [hrBoth.frame_arr "raw.arg1" (by decide)]
        exact ha1
    have hIθ : I θ := by
      refine ⟨hrawθ,
        by simp [θ]; omega,
        ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_⟩
      · rw [hrBoth.frame_var "raw.gate.count"
          (by decide)]
        exact hcountρ
      · simpa [θ, k] using htargetυ
      · simpa [DescriptorPrefixes, θ, k, i] using hprefixυ
      · rw [hrBoth.frame_var "block.baseWires"
          (by decide)]
        exact hbaseρ
      · rw [hrBoth.frame_var "block.zero"
          (by decide)]
        exact hzeroρ
      · rw [hrBoth.frame_var "block.one"
          (by decide)]
        exact honeρ
      · rw [hrBoth.frame_arr "block.inputWire"
          (by decide)]
        exact hinputArrρ
      · rw [hrBoth.frame_arr "block.previousWire"
          (by decide)]
        exact hprevArrρ
      · rw [hrBoth.frame_var "block.slot.count"
          (by decide)]
        exact hslotCountρ
      · simpa [θ, hinυ] using hinρ
      · simpa [θ, houtυ] using houtρ
    exact ⟨θ,
      by simpa [boolBlockTableBody, P]
        using hrBoth,
      hIθ, by simp [θ, k]⟩
  have hle : ∀ ρ, I ρ →
      ρ.vars "raw.gate.i" ≤ gates :=
    fun _ h => h.2.1
  have hcount : ∀ ρ, I ρ →
      ρ.vars "raw.gate.count" = gates :=
    fun _ h => h.2.2.1
  have hloop := Spec.forRangeZero
    "raw.gate.i" "raw.gate.count"
      I gates P hgates hle hcount hstep
  have hpre : I (σ.setVar "raw.gate.i" 0) := by
    refine ⟨?_, by simp [Env.setVar],
      ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, by simp [Env.setVar],
      by simp [Env.setVar]⟩
    · simpa [GenericBoolGateArrays]
        using hrawσ
    · simpa [Env.setVar] using hcountσ
    · simpa [Env.setVar] using htargetσ
    · simpa [Env.setVar,
        DescriptorPrefixes] using hprefixσ
    · simpa [Env.setVar] using hbaseσ
    · simpa [Env.setVar] using hzeroσ
    · simpa [Env.setVar] using honeσ
    · simpa [Env.setVar] using hinputArrσ
    · simpa [Env.setVar] using hprevArrσ
    · simpa [Env.setVar] using hslotCountσ
  obtain ⟨τ, hr, hIτ, hcursorτ⟩ :=
    hloop σ hpre
  rcases hIτ with
    ⟨_, _, _, htargetτ, hprefixτ,
      _, _, _, _, _, _, hinτ, houtτ⟩
  have hfinalPrefix : DescriptorPrefixes D
      (baseGates + gates * 9) τ := by
    simpa [hcursorτ, Nat.mul_comm] using hprefixτ
  have harrays : GateDescriptorArrays D τ := by
    apply descriptorPrefixes_finish D τ
    simpa using hfinalPrefix
  refine ⟨τ, ?_, harrays,
    ?_, hcursorτ, hinτ, houtτ⟩
  · simpa [emitAllBoolBlockDescriptors, P]
      using hr
  · simpa [hcursorτ, Nat.mul_comm]
      using htargetτ

end StrongSpernerGenericBoolBlockTableRAM
end FairDivision.FE.Hardness
