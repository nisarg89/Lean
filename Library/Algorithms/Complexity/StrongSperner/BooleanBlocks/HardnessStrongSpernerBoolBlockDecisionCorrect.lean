import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerBoolBlockDecisionRAM
import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerNumericBoolBlockTarget
import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerDescriptorRepresentationCore
import Mathlib.Tactic

/-!
# Correctness of the physical nine-slot descriptor selector

The finite kind/slot decision tree uses exactly the Boolean macro's
NOT/NOR table. Each prepared wire-role register has a typed finite
address, and the six output registers then describe precisely the
corresponding `boolGateBlock` gate.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBoolBlockDecisionCorrect

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerRawGateArraysRAM
open StrongSpernerBoolBlockLeafRAM
open StrongSpernerBoolBlockDecisionRAM
open StrongSpernerGateDescriptorRAM
open StrongSpernerDescriptorCellStoreRAM

def sourceInputWire
    {inputs gates wires : ℕ}
    (g : FairDivision.FE.BoolGate inputs gates)
    (input : Fin inputs → Fin wires)
    (zero : Fin wires) : Fin wires :=
  match g with
  | .input j => input j
  | _ => zero

def sourcePrev0Wire
    {inputs gates wires : ℕ}
    (g : FairDivision.FE.BoolGate inputs gates)
    (previous : Fin gates → Fin wires)
    (zero : Fin wires) : Fin wires :=
  match g with
  | .negate j => previous j
  | .conj j _ => previous j
  | .disj j _ => previous j
  | .exclusiveOr j _ => previous j
  | _ => zero

def sourcePrev1Wire
    {inputs gates wires : ℕ}
    (g : FairDivision.FE.BoolGate inputs gates)
    (previous : Fin gates → Fin wires)
    (zero : Fin wires) : Fin wires :=
  match g with
  | .conj _ j => previous j
  | .disj _ j => previous j
  | .exclusiveOr _ j => previous j
  | _ => zero

def roleWire
    {inputs gates wires : ℕ}
    (g : FairDivision.FE.BoolGate inputs gates)
    (input : Fin inputs → Fin wires)
    (previous : Fin gates → Fin wires)
    (zero one : Fin wires)
    (out : Fin 9 → Fin wires) :
    WireRole → Fin wires
  | .input => sourceInputWire g input zero
  | .prev0 => sourcePrev0Wire g previous zero
  | .prev1 => sourcePrev1Wire g previous zero
  | .zero => zero
  | .one => one
  | .out0 => out 0
  | .out1 => out 1
  | .out2 => out 2
  | .out3 => out 3
  | .out4 => out 4
  | .out5 => out 5
  | .out6 => out 6
  | .out7 => out 7
  | .out8 => out 8

def BlockWireRegisters
    {inputs gates wires : ℕ}
    (g : FairDivision.FE.BoolGate inputs gates)
    (input : Fin inputs → Fin wires)
    (previous : Fin gates → Fin wires)
    (zero one : Fin wires)
    (out : Fin 9 → Fin wires)
    (slot : Fin 9) (σ : Env) : Prop :=
  σ.vars "source.kind" = boolKind g ∧
  σ.vars "block.slot" = slot.val ∧
  σ.vars "block.out" = (out slot).val ∧
  ∀ r : WireRole,
    r.value σ =
      (roleWire g input previous zero one out r).val

/-- Exhaustive but finite proof of the paper's nine-gate Boolean
macro. The seven cases are the public gate tags; the nine cases are
the fixed local slots. -/
theorem boolBlock_leaf_descriptor
    {inputs gates wires : ℕ}
    (g : FairDivision.FE.BoolGate inputs gates)
    (input : Fin inputs → Fin wires)
    (previous : Fin gates → Fin wires)
    (zero one : Fin wires)
    (out : Fin 9 → Fin wires)
    (slot : Fin 9) :
    let d := blockLeaf (boolKind g) slot.val
    tag0 (boolGateBlock g input previous zero one out slot) = 0 ∧
    tag1 (boolGateBlock g input previous zero one out slot) =
      (if d.nor then 1 else 0) ∧
    arity (boolGateBlock g input previous zero one out slot) =
      (if d.nor then 3 else 2) ∧
    firstAddress
      (boolGateBlock g input previous zero one out slot) =
      (roleWire g input previous zero one out d.source).val ∧
    secondAddress
      (boolGateBlock g input previous zero one out slot) =
      (if d.nor then
        (roleWire g input previous zero one out d.second).val
        else (out slot).val) ∧
    thirdAddress
      (boolGateBlock g input previous zero one out slot) =
      (if d.nor then (out slot).val else 0) := by
  cases g with
  | input j =>
      fin_cases slot <;>
        simp [boolGateBlock, blockLeaf,
          firstRole, isNorSlot, secondRole,
          roleWire, sourceInputWire,
          sourcePrev0Wire, sourcePrev1Wire,
          boolKind, tag0, tag1, arity,
          firstAddress, secondAddress,
          thirdAddress]
  | constant b =>
      cases b <;> fin_cases slot <;>
        simp [boolGateBlock, blockLeaf,
          firstRole, isNorSlot, secondRole,
          roleWire, sourceInputWire,
          sourcePrev0Wire, sourcePrev1Wire,
          boolKind, tag0, tag1, arity,
          firstAddress, secondAddress,
          thirdAddress]
  | negate j =>
      fin_cases slot <;>
        simp [boolGateBlock, blockLeaf,
          firstRole, isNorSlot, secondRole,
          roleWire, sourceInputWire,
          sourcePrev0Wire, sourcePrev1Wire,
          boolKind, tag0, tag1, arity,
          firstAddress, secondAddress,
          thirdAddress]
  | conj j k =>
      fin_cases slot <;>
        simp [boolGateBlock, blockLeaf,
          firstRole, isNorSlot, secondRole,
          roleWire, sourceInputWire,
          sourcePrev0Wire, sourcePrev1Wire,
          boolKind, tag0, tag1, arity,
          firstAddress, secondAddress,
          thirdAddress]
  | disj j k =>
      fin_cases slot <;>
        simp [boolGateBlock, blockLeaf,
          firstRole, isNorSlot, secondRole,
          roleWire, sourceInputWire,
          sourcePrev0Wire, sourcePrev1Wire,
          boolKind, tag0, tag1, arity,
          firstAddress, secondAddress,
          thirdAddress]
  | exclusiveOr j k =>
      fin_cases slot <;>
        simp [boolGateBlock, blockLeaf,
          firstRole, isNorSlot, secondRole,
          roleWire, sourceInputWire,
          sourcePrev0Wire, sourcePrev1Wire,
          boolKind, tag0, tag1, arity,
          firstAddress, secondAddress,
          thirdAddress]

/-- The fixed selector produces `DescriptorRegisters` for one exact
Boolean-block gate; the six-column store can immediately consume them. -/
theorem boolBlockDecision_prepares_gate
    {inputs gates wires B : ℕ}
    (g : FairDivision.FE.BoolGate inputs gates)
    (input : Fin inputs → Fin wires)
    (previous : Fin gates → Fin wires)
    (zero one : Fin wires)
    (out : Fin 9 → Fin wires)
    (slot : Fin 9)
    (hB : 9 < B) (hwires : wires < B) :
    Spec B
      (fun σ => BlockWireRegisters g input previous
        zero one out slot σ)
      boolBlockDecision.compile
      (fun σ τ =>
        DescriptorRegisters
          (boolGateBlock g input previous
            zero one out slot) τ ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (4 * boolBlockDecision.height + 12) := by
  intro σ ⟨hkind, hslot, hout, hroles⟩
  have hkB : σ.vars "source.kind" < B := by
    rw [hkind]
    exact (boolKind_lt_seven g).trans (by omega)
  have hsB : σ.vars "block.slot" < B := by
    rw [hslot]
    exact slot.isLt.trans (by omega)
  have hrB : ∀ r : WireRole, r.value σ < B := by
    intro r
    rw [hroles r]
    exact (roleWire g input previous
      zero one out r).isLt.trans hwires
  have hoB : σ.vars "block.out" < B := by
    rw [hout]
    exact (out slot).isLt.trans hwires
  obtain ⟨τ, hr, hresult, harr,
    hin, houtτ⟩ :=
    BlockDecision.compile_run B hB
      boolBlockDecision σ hkB hsB hrB hoB
  have hchoice :
      boolBlockDecision.value σ =
        blockLeaf (boolKind g) slot.val := by
    rw [boolBlockDecision_value σ
      (by simpa [hkind] using boolKind_lt_seven g)
      (by simpa [hslot] using slot.isLt),
      hkind, hslot]
  rw [hchoice] at hresult
  have hsemantic := boolBlock_leaf_descriptor
    g input previous zero one out slot
  dsimp at hsemantic
  rcases hsemantic with
    ⟨h0, h1, ha, hu, hv, hw⟩
  rcases hresult with
    ⟨hr0, hr1, hra, hru, hrv, hrw⟩
  let gate := boolGateBlock g input previous
    zero one out slot
  let d := blockLeaf (boolKind g) slot.val
  have hfields : DescriptorRegisters gate τ := by
    intro f
    cases f with
    | tag0 =>
        simpa [DescriptorField.registerName,
          DescriptorField.value, gate]
          using hr0.trans h0.symm
    | tag1 =>
        simpa [DescriptorField.registerName,
          DescriptorField.value, gate, d]
          using hr1.trans h1.symm
    | arity =>
        simpa [DescriptorField.registerName,
          DescriptorField.value, gate, d]
          using hra.trans ha.symm
    | first =>
        have hfirst : τ.vars "gate.u" =
            firstAddress gate := by
          calc
            τ.vars "gate.u" = d.source.value σ := hru
            _ = (roleWire g input previous
                zero one out d.source).val :=
              hroles d.source
            _ = firstAddress gate := hu.symm
        simpa [DescriptorField.registerName,
          DescriptorField.value] using hfirst
    | second =>
        have hsecond : τ.vars "gate.v" =
            secondAddress gate := by
          calc
            τ.vars "gate.v" =
                (if d.nor then d.second.value σ else σ.vars "block.out") := hrv
            _ = (if d.nor then
                (roleWire g input previous zero one out d.second).val
                else (out slot).val) := by rw [hroles d.second, hout]
            _ = secondAddress gate := hv.symm
        simpa [DescriptorField.registerName,
          DescriptorField.value] using hsecond
    | third =>
        have hthird : τ.vars "gate.w" =
            thirdAddress gate := by
          calc
            τ.vars "gate.w" =
                (if d.nor then σ.vars "block.out" else 0) := hrw
            _ = (if d.nor then (out slot).val else 0) := by rw [hout]
            _ = thirdAddress gate := hw.symm
        simpa [DescriptorField.registerName,
          DescriptorField.value] using hthird
  exact ⟨τ, hr, hfields, harr, hin, houtτ⟩

end StrongSpernerBoolBlockDecisionCorrect
end FairDivision.FE.Hardness
