import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerBoolBlockSlotsRAM
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Physical six-column producer for every Boolean simulation block

An outer counted loop visits the original parsed Boolean gates. The
inner nine-slot loop fills each exact Pure-Circuit macro block. Given
the already represented base-gate prefix and the two physical wire
maps, this is a fixed RAM producer for the whole Boolean-block region
of the paper circuit.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBoolBlockTableRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerRawDescriptorFinish
open StrongSpernerBoolBlockSlotsRAM
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerGateDescriptorRAM
open MarketTagArrayPrefix

def BoolBlockTableInvariant
    {N M gates baseWires baseGates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (base : PureCircuit baseWires baseGates)
    (input : Fin (N * Nat.size M) → Fin baseWires)
    (zero one : Fin baseWires)
    (initialIn initialOut : List ℕ)
    (ρ : Env) : Prop :=
  let D := boolBlockRawCircuit base C.circuit
    input zero one
  RawSourceDescriptorArrays C ρ ∧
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
    List.ofFn (fun a : Fin (N * Nat.size M) =>
      (boolBlockWireCode baseWires gates
        (.inl (input a))).val) ∧
  ρ.arrs "block.previousWire" =
    List.ofFn (fun a : Fin gates =>
      (boolBlockGateWire (baseWires := baseWires)
        C.circuit a).val) ∧
  ρ.vars "block.slot.count" = 9 ∧
  ρ.inp = initialIn ∧ ρ.out = initialOut

def boolBlockTableBody : Com :=
  .seq emitNineBoolBlockDescriptors
    (.assign "raw.gate.i"
      (.add (.var "raw.gate.i") (.lit 1)))

def emitAllBoolBlockDescriptors : Com :=
  .seq (.assign "raw.gate.i" (.lit 0))
    (.while (.lt (.var "raw.gate.i")
      (.var "raw.gate.count"))
      boolBlockTableBody)

theorem emitAllBoolBlockDescriptors_spec
    {N M gates baseWires baseGates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (base : PureCircuit baseWires baseGates)
    (input : Fin (N * Nat.size M) → Fin baseWires)
    (zero one : Fin baseWires)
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
          List.ofFn (fun a : Fin (N * Nat.size M) =>
            (boolBlockWireCode baseWires gates
              (.inl (input a))).val) ∧
        σ.arrs "block.previousWire" =
          List.ofFn (fun a : Fin gates =>
            (boolBlockGateWire (baseWires := baseWires)
              C.circuit a).val) ∧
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
  let D := boolBlockRawCircuit base C.circuit
    input zero one
  let I := BoolBlockTableInvariant C base input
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
      (emitNineBoolBlockDescriptors_spec C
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
      have hCursor : υ.vars "raw.gate.i" = k := hcursorυ
      simpa only [hCursor] using
        (evalB_var (B := B) (σ := υ)
          (x := "raw.gate.i")
          (by simpa only [hCursor] using
            hlt.trans hgates))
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
    have hrawθ : RawSourceDescriptorArrays C θ := by
      rcases hrawρ with ⟨hk, ha0, ha1, ho⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hrBoth.frame_arr "raw.kind" (by decide)]
        exact hk
      · rw [hrBoth.frame_arr "raw.arg0" (by decide)]
        exact ha0
      · rw [hrBoth.frame_arr "raw.arg1" (by decide)]
        exact ha1
      · rw [hrBoth.frame_arr "raw.output" (by decide)]
        exact ho
    have hIθ : I θ := by
      refine ⟨hrawθ,
        by simp [θ]; omega,
        ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_⟩
      · rw [hrBoth.frame_var "raw.gate.count"
          (by decide)]
        exact hcountρ
      · simpa [θ, k] using htargetυ
      · simpa [θ, k, i, DescriptorPrefixes] using hprefixυ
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
    · simpa [RawSourceDescriptorArrays]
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

end StrongSpernerBoolBlockTableRAM
end FairDivision.FE.Hardness
