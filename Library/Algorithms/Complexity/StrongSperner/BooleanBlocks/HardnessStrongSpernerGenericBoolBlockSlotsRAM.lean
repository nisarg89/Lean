import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerGenericBoolBlockDescriptorRAM
import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerBoolBlockSlotsRAM
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Nine-slot traversal for any represented Boolean circuit

The physical slot loop is shared by the public raw circuit and by the
corrected parallel circuit.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerGenericBoolBlockSlotsRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerGenericBoolGateMemory
open StrongSpernerGenericBoolBlockDescriptorRAM
open StrongSpernerBoolBlockSlotsRAM
open StrongSpernerBoolBlockNumericAddresses
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerBoolBlockDecisionRAM

def GenericBoolBlockSlotInvariant
    {inputs outputs gates baseWires baseGates : ℕ}
    (Q : FairDivision.FE.BoolCircuit inputs outputs gates)
    (base : PureCircuit baseWires baseGates)
    (input : Fin (inputs) → Fin baseWires)
    (zero one : Fin baseWires)
    (i : Fin gates) (initialIn initialOut : List ℕ)
    (ρ : Env) : Prop :=
  let D := boolBlockRawCircuit base Q
    input zero one
  GenericBoolGateArrays Q ρ ∧
  ρ.vars "raw.gate.i" = i.val ∧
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
  ρ.vars "block.slot" ≤ 9 ∧
  ρ.vars "block.slot.count" = 9 ∧
  ρ.vars "source.gate.i" =
    baseGates + 9 * i.val + ρ.vars "block.slot" ∧
  DescriptorPrefixes D
    (baseGates + 9 * i.val +
      ρ.vars "block.slot") ρ ∧
  ρ.inp = initialIn ∧ ρ.out = initialOut

theorem emitNineGenericBoolBlockDescriptors_spec
    {inputs outputs gates baseWires baseGates B : ℕ}
    (Q : FairDivision.FE.BoolCircuit inputs outputs gates)
    (base : PureCircuit baseWires baseGates)
    (input : Fin (inputs) → Fin baseWires)
    (zero one : Fin baseWires)
    (i : Fin gates)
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
        σ.vars "raw.gate.i" = i.val ∧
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
        σ.vars "block.slot.count" = 9 ∧
        σ.vars "source.gate.i" =
          baseGates + 9 * i.val ∧
        DescriptorPrefixes D
          (baseGates + 9 * i.val) σ)
      emitNineBoolBlockDescriptors
      (fun σ τ =>
        DescriptorPrefixes D
          (baseGates + 9 * (i.val + 1)) τ ∧
        τ.vars "source.gate.i" =
          baseGates + 9 * (i.val + 1) ∧
        τ.vars "raw.gate.i" = i.val ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((boolBlockGateBudget + 12) * 9 + 6) := by
  dsimp
  intro σ ⟨hrawσ, hsourceσ,
    hbaseσ, hzeroσ, honeσ,
    hinputArrσ, hprevArrσ,
    hcountσ, htargetσ, hprefixσ⟩
  let D := boolBlockRawCircuit base Q
    input zero one
  let I := GenericBoolBlockSlotInvariant
    Q base input zero one i σ.inp σ.out
  have hstep : Spec B
      (fun ρ => I ρ ∧ ρ.vars "block.slot" < 9)
      boolBlockSlotBody
      (fun ρ θ => I θ ∧
        θ.vars "block.slot" =
          ρ.vars "block.slot" + 1)
      (boolBlockGateBudget + 8) := by
    intro ρ ⟨⟨hrawρ, hsourceρ,
      hbaseρ, hzeroρ, honeρ,
      hinputArrρ, hprevArrρ,
      hslotLe, hcountρ, htargetρ,
      hprefixρ, hinρ, houtρ⟩,
      hslotLt⟩
    let s : Fin 9 := ⟨ρ.vars "block.slot", hslotLt⟩
    let j := boolBlockGateCode baseGates gates
      (.inr (i, s))
    have htargetJ : ρ.vars "source.gate.i" =
        j.val := by
      rw [htargetρ, boolBlockGateCode_right_val]
    obtain ⟨υ, hrGate, hprefixυ,
      htargetυ, hsourceυ,
      hinυ, houtυ⟩ :=
      (emitGenericBoolBlockDescriptor_spec Q base
        input zero one i s hB hinputs
        hgates hwires houtputGates)
        ρ ⟨hrawρ, hsourceρ, htargetJ,
          hbaseρ, rfl, hzeroρ,
          honeρ, hinputArrρ,
          hprevArrρ, by simpa [j,
            boolBlockGateCode_right_val]
            using hprefixρ⟩
    have htargetB : j.val + 1 < B := by
      have hj : j.val < baseGates + gates * 9 :=
        j.isLt
      omega
    have eidx :
        (Expr.var "source.gate.i").evalB B υ =
          some j.val := by
      have htargetVal : υ.vars "source.gate.i" = j.val := htargetυ
      simpa only [htargetVal] using
        (evalB_var (B := B) (σ := υ)
          (x := "source.gate.i")
          (by rw [htargetVal]; omega))
    have eone : (Expr.lit 1).evalB B υ = some 1 :=
      evalB_lit (by omega)
    have enext :
        (Expr.add (.var "source.gate.i")
          (.lit 1)).evalB B υ =
            some (j.val + 1) := by
      simpa only [Bop.apply_add] using
        (evalB_bin (op := .add) eidx eone
          (by simpa only [htargetυ,
              Bop.apply_add] using htargetB))
    let κ := υ.setVar "source.gate.i" (j.val + 1)
    have hrTarget : Run B
        (.assign "source.gate.i"
          (.add (.var "source.gate.i") (.lit 1)))
          υ κ 4 := by
      simpa [κ, Expr.size] using Run.assign enext
    have hslotυ : υ.vars "block.slot" =
        s.val := by
      rw [hrGate.frame_var "block.slot" (by decide)]
    have hslotκ : κ.vars "block.slot" =
        s.val := by simpa [κ] using hslotυ
    have eslot :
        (Expr.var "block.slot").evalB B κ =
          some s.val := by
      simpa [hslotκ] using
        (evalB_var (B := B) (σ := κ)
          (x := "block.slot")
          (by simpa [hslotκ] using
            s.isLt.trans (by omega)))
    have eslotNext :
        (Expr.add (.var "block.slot")
          (.lit 1)).evalB B κ =
            some (s.val + 1) := by
      simpa only [Bop.apply_add] using
        (evalB_bin (op := .add) eslot
          (evalB_lit (by omega))
          (by simpa only [hslotκ,
              Bop.apply_add] using
            (show s.val + 1 < B by omega)))
    let θ := κ.setVar "block.slot" (s.val + 1)
    have hrSlot : Run B
        (.assign "block.slot"
          (.add (.var "block.slot") (.lit 1)))
          κ θ 4 := by
      simpa [θ, Expr.size] using
        Run.assign eslotNext
    have hrawθ : GenericBoolGateArrays Q θ := by
      have hk : θ.arrs "raw.kind" =
          ρ.arrs "raw.kind" :=
        (hrGate.seq (hrTarget.seq hrSlot)).frame_arr "raw.kind" (by decide)
      have ha0 : θ.arrs "raw.arg0" =
          ρ.arrs "raw.arg0" :=
        (hrGate.seq (hrTarget.seq hrSlot)).frame_arr "raw.arg0" (by decide)
      have ha1 : θ.arrs "raw.arg1" =
          ρ.arrs "raw.arg1" :=
        (hrGate.seq (hrTarget.seq hrSlot)).frame_arr "raw.arg1" (by decide)
      simpa [GenericBoolGateArrays,
        hk, ha0, ha1] using hrawρ
    have hIθ : I θ := by
      refine ⟨hrawθ, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hrSlot.frame_var "raw.gate.i"
          (by decide),
          hrTarget.frame_var "raw.gate.i"
            (by decide)]
        exact hsourceυ
      · exact (hrGate.seq (hrTarget.seq hrSlot)).frame_var "block.baseWires" (by decide)
            |>.trans hbaseρ
      · exact (hrGate.seq (hrTarget.seq hrSlot)).frame_var "block.zero" (by decide)
            |>.trans hzeroρ
      · exact (hrGate.seq (hrTarget.seq hrSlot)).frame_var "block.one" (by decide)
            |>.trans honeρ
      · have harr := (hrGate.seq
          (hrTarget.seq hrSlot)).frame_arr
            "block.inputWire" (by decide)
        simpa [harr] using hinputArrρ
      · have harr := (hrGate.seq
          (hrTarget.seq hrSlot)).frame_arr
            "block.previousWire" (by decide)
        simpa [harr] using hprevArrρ
      · simp [θ]
      · rw [hrSlot.frame_var "block.slot.count"
          (by decide),
          hrTarget.frame_var "block.slot.count"
            (by decide),
          hrGate.frame_var "block.slot.count"
            (by decide)]
        exact hcountρ
      · simp [θ, κ, j,
          boolBlockGateCode_right_val]
        omega
      · simpa [θ, κ, j, DescriptorPrefixes, Env.setVar, Nat.add_assoc,
          boolBlockGateCode_right_val]
          using hprefixυ
      · rw [hrSlot.frame_inp (by decide),
          hrTarget.frame_inp (by decide), hinυ]
        exact hinρ
      · rw [hrSlot.out_eq (by decide),
          hrTarget.out_eq (by decide), houtυ]
        exact houtρ
    refine ⟨θ, ?_, hIθ, ?_⟩
    · simpa [boolBlockSlotBody,
        boolBlockGateBudget] using
        hrGate.seq (hrTarget.seq hrSlot)
    · simp [θ, κ, s]
  have hle : ∀ ρ, I ρ →
      ρ.vars "block.slot" ≤ 9 :=
    fun _ h => h.2.2.2.2.2.2.2.1
  have hcount : ∀ ρ, I ρ →
      ρ.vars "block.slot.count" = 9 :=
    fun _ h => h.2.2.2.2.2.2.2.2.1
  have hloop := Spec.forRangeZero
    "block.slot" "block.slot.count"
      I 9 (boolBlockGateBudget + 8)
      (by omega) hle hcount hstep
  have hpre : I (σ.setVar "block.slot" 0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
      ?_, by simp [Env.setVar], ?_, ?_,
      ?_, by simp [Env.setVar],
      by simp [Env.setVar]⟩
    · simpa [GenericBoolGateArrays]
        using hrawσ
    · simpa [Env.setVar] using hsourceσ
    · simpa [Env.setVar] using hbaseσ
    · simpa [Env.setVar] using hzeroσ
    · simpa [Env.setVar] using honeσ
    · simpa [Env.setVar] using hinputArrσ
    · simpa [Env.setVar] using hprevArrσ
    · simpa [Env.setVar] using hcountσ
    · simpa [Env.setVar] using htargetσ
    · simpa [Env.setVar,
        DescriptorPrefixes] using hprefixσ
  obtain ⟨τ, hr, hIτ, hslotτ⟩ :=
    hloop σ hpre
  rcases hIτ with
    ⟨_, hsourceτ, _, _, _, _, _, _, _,
      htargetτ, hprefixτ, hinτ, houtτ⟩
  refine ⟨τ, ?_, ?_, ?_, hsourceτ,
    hinτ, houtτ⟩
  · simpa [emitNineBoolBlockDescriptors,
      boolBlockGateBudget] using hr
  · simpa [hslotτ, Nat.mul_add, Nat.add_assoc] using hprefixτ
  · simpa [hslotτ, Nat.mul_add, Nat.add_assoc] using htargetτ

end StrongSpernerGenericBoolBlockSlotsRAM
end FairDivision.FE.Hardness
