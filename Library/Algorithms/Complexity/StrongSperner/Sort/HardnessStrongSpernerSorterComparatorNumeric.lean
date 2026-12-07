import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitComparatorGates
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerGateDescriptorRAM
import Mathlib.Tactic

/-!
# Six numeric fields of one paper sorter comparator

The source writer does not inspect a `PureGate` while it runs.  Its
five-slot comparator loop computes these six numbers from the two
current wire addresses and the next five fresh wire addresses.  This
file identifies the resulting records with the manuscript's concrete
five-gate comparator.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerSorterComparatorNumeric

open StrongSpernerGateDescriptorRAM

structure Descriptor where
  tag0 : ℕ
  tag1 : ℕ
  arity : ℕ
  first : ℕ
  second : ℕ
  third : ℕ
  deriving DecidableEq

def typedDescriptor {wires : ℕ} (g : PureGate wires) : Descriptor :=
  ⟨tag0 g, tag1 g, arity g,
    firstAddress g, secondAddress g, thirdAddress g⟩

/-- For a comparator with two current input wires `left,right`, the
fresh wires are `base, ..., base+4` in slot order. -/
def comparatorDescriptor
    (left right base slot : ℕ) : Descriptor :=
  if slot = 0 then
    ⟨0, 0, 2, left, base, 0⟩
  else if slot = 1 then
    ⟨0, 0, 2, right, base + 1, 0⟩
  else if slot = 2 then
    ⟨0, 1, 3, base, base + 1, base + 2⟩
  else if slot = 3 then
    ⟨0, 1, 3, left, right, base + 3⟩
  else
    ⟨0, 0, 2, base + 3, base + 4, 0⟩

/-- The arithmetic descriptor is exactly the `PureGate` descriptor
for each of the five actual comparator gates. -/
theorem comparatorDescriptor_typed
    {wires : ℕ}
    (left right : Fin wires)
    (out : Fin 5 → Fin wires)
    (base : ℕ)
    (hout : ∀ slot : Fin 5,
      (out slot).val = base + slot.val)
    (slot : Fin 5) :
    comparatorDescriptor left.val right.val base slot.val =
      typedDescriptor
        (pureComparatorGate left right out slot) := by
  fin_cases slot <;>
    simp [comparatorDescriptor, typedDescriptor,
      pureComparatorGate, tag0, tag1, arity,
      firstAddress, secondAddress, thirdAddress,
      hout]

/-- Every field is below one RAM word bound when the three wire
addresses and all five fresh wires fit. -/
theorem comparatorDescriptor_bound
    (left right base B : ℕ)
    (hB : 3 < B)
    (hleft : left < B)
    (hright : right < B)
    (hbase : base + 4 < B)
    (slot : Fin 5) :
    let d := comparatorDescriptor left right base slot.val
    d.tag0 < B ∧ d.tag1 < B ∧ d.arity < B ∧
      d.first < B ∧ d.second < B ∧ d.third < B := by
  fin_cases slot <;>
    simp [comparatorDescriptor] <;> omega

/-- The descriptor lookup itself has a fixed five-branch decision
tree. This is the source-level reference for the physical selector. -/
theorem comparatorDescriptor_slot_cases
    (left right base slot : ℕ) :
    comparatorDescriptor left right base slot =
      if slot = 0 then
        ⟨0, 0, 2, left, base, 0⟩
      else if slot = 1 then
        ⟨0, 0, 2, right, base + 1, 0⟩
      else if slot = 2 then
        ⟨0, 1, 3, base, base + 1, base + 2⟩
      else if slot = 3 then
        ⟨0, 1, 3, left, right, base + 3⟩
      else
        ⟨0, 0, 2, base + 3, base + 4, 0⟩ := rfl

end StrongSpernerSorterComparatorNumeric
end FairDivision.FE.Hardness
