import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawGateDecode
import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitBoolBlock
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerGateDescriptorRAM
import Mathlib.Tactic

/-!
# Numeric target of the nine-gate Boolean simulation block

The descriptor builder must not refer to a typed source gate as an
oracle. It receives only a tag and two numeric operands from the
four raw arrays. This total finite decoder defines the exact six
Pure-Circuit descriptor fields for each of the nine local slots.
It is the specification for the subsequent fixed RAM decision tree.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerNumericBoolBlockTarget

open StrongSpernerRawGateArraysRAM
open StrongSpernerRawGateDecode
open StrongSpernerGateDescriptorRAM

/-- A numeric gate record plus finite wire maps determines one local
Pure-Circuit gate or fails on a malformed raw record. -/
def rawBoolBlockGate?
    {inputs gates wires : ℕ}
    (kind arg0 arg1 : ℕ)
    (input : Fin inputs → Fin wires)
    (previous : Fin gates → Fin wires)
    (zero one : Fin wires)
    (out : Fin 9 → Fin wires)
    (slot : Fin 9) : Option (PureGate wires) :=
  (decodeRawBoolGate inputs gates kind arg0 arg1).map
    fun g => boolGateBlock g input previous
      zero one out slot

/-- The six exact descriptor cells of one local gate. -/
def pureGateDescriptor {wires : ℕ}
    (g : PureGate wires) :
    ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (tag0 g, tag1 g, arity g,
    firstAddress g, secondAddress g,
    thirdAddress g)

def rawBoolBlockDescriptor?
    {inputs gates wires : ℕ}
    (kind arg0 arg1 : ℕ)
    (input : Fin inputs → Fin wires)
    (previous : Fin gates → Fin wires)
    (zero one : Fin wires)
    (out : Fin 9 → Fin wires)
    (slot : Fin 9) :
    Option (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (rawBoolBlockGate? kind arg0 arg1
    input previous zero one out slot).map
      pureGateDescriptor

theorem rawBoolBlockGate?_exact
    {inputs gates wires : ℕ}
    (g : FairDivision.FE.BoolGate inputs gates)
    (input : Fin inputs → Fin wires)
    (previous : Fin gates → Fin wires)
    (zero one : Fin wires)
    (out : Fin 9 → Fin wires)
    (slot : Fin 9) :
    rawBoolBlockGate?
      (boolKind g) (boolFirstOperand g)
      (boolSecondOperand g)
      input previous zero one out slot =
        some (boolGateBlock g input previous
          zero one out slot) := by
  simp [rawBoolBlockGate?, decodeRawBoolGate_exact]

theorem rawBoolBlockDescriptor?_exact
    {inputs gates wires : ℕ}
    (g : FairDivision.FE.BoolGate inputs gates)
    (input : Fin inputs → Fin wires)
    (previous : Fin gates → Fin wires)
    (zero one : Fin wires)
    (out : Fin 9 → Fin wires)
    (slot : Fin 9) :
    rawBoolBlockDescriptor?
      (boolKind g) (boolFirstOperand g)
      (boolSecondOperand g)
      input previous zero one out slot =
        some (pureGateDescriptor
          (boolGateBlock g input previous
            zero one out slot)) := by
  simp [rawBoolBlockDescriptor?,
    rawBoolBlockGate?_exact]

theorem rawBoolBlockDescriptor?_at
    {N M gates wires : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (σ : Lax808846Proofs.Imp.Env)
    (h : StrongSpernerRawDescriptorFinish.RawSourceDescriptorArrays
      C σ)
    (input : Fin (N * Nat.size M) → Fin wires)
    (previous : Fin gates → Fin wires)
    (zero one : Fin wires)
    (out : Fin 9 → Fin wires)
    (i : Fin gates) (slot : Fin 9) :
    rawBoolBlockDescriptor?
      ((σ.arrs "raw.kind")[i.val]'(by rw [h.1]; simp [kindWords]))
      ((σ.arrs "raw.arg0")[i.val]'(by rw [h.2.1]; simp [firstOperandWords]))
      ((σ.arrs "raw.arg1")[i.val]'(by rw [h.2.2.1]; simp [secondOperandWords]))
      input previous zero one out slot =
      some (pureGateDescriptor
        (boolGateBlock (C.circuit.gate i)
          input previous zero one out slot)) := by
  rcases h with ⟨hk, ha0, ha1, _⟩
  simp only [hk, ha0, ha1, kindWords, firstOperandWords, secondOperandWords, List.getElem_ofFn]
  simpa using
    rawBoolBlockDescriptor?_exact
      (C.circuit.gate i) input previous
      zero one out slot

end StrongSpernerNumericBoolBlockTarget
end FairDivision.FE.Hardness
