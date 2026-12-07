import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerBoolBlockDescriptorRAM
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Fixed traversal of one nine-gate Boolean macro block

The local slot cursor runs from 0 through 8. The final Pure-Circuit
descriptor cursor advances in lockstep, and each pass invokes the
fixed physical one-gate producer.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBoolBlockSlotsRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerRawDescriptorFinish
open StrongSpernerBoolBlockDescriptorRAM
open StrongSpernerBoolBlockNumericAddresses
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerBoolBlockDecisionRAM

def boolBlockGateBudget : ℕ :=
  9 + 67 + (4 * boolBlockDecision.height + 12) + 18

def BoolBlockSlotInvariant
    {N M gates baseWires baseGates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (base : PureCircuit baseWires baseGates)
    (input : Fin (N * Nat.size M) → Fin baseWires)
    (zero one : Fin baseWires)
    (i : Fin gates) (initialIn initialOut : List ℕ)
    (ρ : Env) : Prop :=
  let D := boolBlockRawCircuit base C.circuit
    input zero one
  RawSourceDescriptorArrays C ρ ∧
  ρ.vars "raw.gate.i" = i.val ∧
  ρ.vars "block.baseWires" = baseWires ∧
  ρ.vars "block.zero" =
    (boolBlockWireCode baseWires gates (.inl zero)).val ∧
  ρ.vars "block.one" =
    (boolBlockWireCode baseWires gates (.inl one)).val ∧
  ρ.arrs "block.inputWire" =
    List.ofFn (fun a : Fin (N * Nat.size M) =>
      (boolBlockWireCode baseWires gates
        (.inl (input a))).val) ∧
  ρ.arrs "block.previousWire" =
    List.ofFn (fun a : Fin gates =>
      (boolBlockGateWire (baseWires := baseWires)
        C.circuit a).val) ∧
  ρ.vars "block.slot" ≤ 9 ∧
  ρ.vars "block.slot.count" = 9 ∧
  ρ.vars "source.gate.i" =
    baseGates + 9 * i.val + ρ.vars "block.slot" ∧
  DescriptorPrefixes D
    (baseGates + 9 * i.val +
      ρ.vars "block.slot") ρ ∧
  ρ.inp = initialIn ∧ ρ.out = initialOut

def boolBlockSlotBody : Com :=
  .seq emitBoolBlockDescriptor
    (.seq
      (.assign "source.gate.i"
        (.add (.var "source.gate.i") (.lit 1)))
      (.assign "block.slot"
        (.add (.var "block.slot") (.lit 1))))

def emitNineBoolBlockDescriptors : Com :=
  .seq (.assign "block.slot" (.lit 0))
    (.while (.lt (.var "block.slot")
      (.var "block.slot.count"))
      boolBlockSlotBody)

theorem emitNineBoolBlockDescriptors_spec
    {N M gates baseWires baseGates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (base : PureCircuit baseWires baseGates)
    (input : Fin (N * Nat.size M) → Fin baseWires)
    (zero one : Fin baseWires)
    (i : Fin gates)
    (hB : 9 < B)
    (hinputs : N * Nat.size M < B)
    (hgates : gates < B)
    (hwires : baseWires + gates * 9 < B)
    (houtputGates : baseGates + gates * 9 < B) :
    let D := boolBlockRawCircuit base C.circuit
      input zero one
    Spec B
      (fun σ =>
        RawSourceDescriptorArrays C σ ∧
        σ.vars "raw.gate.i" = i.val ∧
        σ.vars "block.baseWires" = baseWires ∧
        σ.vars "block.zero" =
          (boolBlockWireCode baseWires gates
            (.inl zero)).val ∧
        σ.vars "block.one" =
          (boolBlockWireCode baseWires gates
            (.inl one)).val ∧
        σ.arrs "block.inputWire" =
          List.ofFn (fun a : Fin (N * Nat.size M) =>
            (boolBlockWireCode baseWires gates
              (.inl (input a))).val) ∧
        σ.arrs "block.previousWire" =
          List.ofFn (fun a : Fin gates =>
            (boolBlockGateWire (baseWires := baseWires)
              C.circuit a).val) ∧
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
  let D := boolBlockRawCircuit base C.circuit
    input zero one
  let I := BoolBlockSlotInvariant
    C base input zero one i σ.inp σ.out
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
      (emitBoolBlockDescriptor_spec C base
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
      have hCurrent : υ.vars "source.gate.i" = j.val := htargetυ
      simpa only [hCurrent] using
        (evalB_var (B := B) (σ := υ)
          (x := "source.gate.i")
          (by simpa only [hCurrent] using
            lt_of_lt_of_le j.isLt (by omega)))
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
    have rBody := hrGate.seq (hrTarget.seq hrSlot)
    have hrawθ : RawSourceDescriptorArrays C θ := by
      have hk : θ.arrs "raw.kind" =
          ρ.arrs "raw.kind" :=
        rBody.frame_arr "raw.kind" (by decide)
      have ha0 : θ.arrs "raw.arg0" =
          ρ.arrs "raw.arg0" :=
        rBody.frame_arr "raw.arg0" (by decide)
      have ha1 : θ.arrs "raw.arg1" =
          ρ.arrs "raw.arg1" :=
        rBody.frame_arr "raw.arg1" (by decide)
      have ho : θ.arrs "raw.output" =
          ρ.arrs "raw.output" :=
        rBody.frame_arr "raw.output" (by decide)
      simpa [RawSourceDescriptorArrays,
        hk, ha0, ha1, ho] using hrawρ
    have hIθ : I θ := by
      refine ⟨hrawθ, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hrSlot.frame_var "raw.gate.i"
          (by decide),
          hrTarget.frame_var "raw.gate.i"
            (by decide)]
        exact hsourceυ
      · exact (rBody.frame_var "block.baseWires" (by decide)).trans hbaseρ
      · exact (rBody.frame_var "block.zero" (by decide)).trans hzeroρ
      · exact (rBody.frame_var "block.one" (by decide)).trans honeρ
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
      · simpa [θ, κ, j, DescriptorPrefixes, Nat.add_assoc,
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
        rBody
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
    · simpa [RawSourceDescriptorArrays]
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
  have hFinishIndex : baseGates + 9 * i.val + 9 = baseGates + 9 * (i.val + 1) := by ring
  refine ⟨τ, ?_, ?_, ?_, hsourceτ,
    hinτ, houtτ⟩
  · simpa [emitNineBoolBlockDescriptors,
      boolBlockGateBudget] using hr
  · simpa only [hslotτ, hFinishIndex] using hprefixτ
  · simpa only [hslotτ, hFinishIndex] using htargetτ

end StrongSpernerBoolBlockSlotsRAM
end FairDivision.FE.Hardness
