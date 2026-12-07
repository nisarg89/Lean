import Algorithms.Complexity.PureCircuit.Representation.HardnessPureCircuitGateSatisfactionExt

/-!
# Replacing a finite family of wire values

The old-cycle repair changes precisely one companion wire per unary
root. This generic finite replacement gives exact at/away equations
from injective wire addresses; downstream circuits can use the away
equation to retain their original gate satisfaction proofs.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open scoped Classical

/-- Replace the values at an injectively indexed finite wire family. -/
noncomputable def replaceWireValues
    {n : ℕ} {α : Type*}
    (value : Fin n → PureValue)
    (address : α → Fin n)
    (replacement : α → PureValue) :
    Fin n → PureValue := fun v =>
  if h : ∃ i : α, address i = v then
    replacement (Classical.choose h)
  else value v

/-- A designated wire receives its designated new value. -/
theorem replaceWireValues_at
    {n : ℕ} {α : Type*}
    (value : Fin n → PureValue)
    (address : α → Fin n)
    (replacement : α → PureValue)
    (hinj : Function.Injective address)
    (i : α) :
    replaceWireValues value address replacement (address i) =
      replacement i := by
  classical
  have hex : ∃ j : α, address j = address i := ⟨i, rfl⟩
  change (if h : ∃ j : α, address j = address i then
    replacement (Classical.choose h) else value (address i)) =
      replacement i
  rw [dif_pos hex]
  exact congrArg replacement
    (hinj (Classical.choose_spec hex))

/-- A wire outside the replacement family keeps its original value. -/
theorem replaceWireValues_away
    {n : ℕ} {α : Type*}
    (value : Fin n → PureValue)
    (address : α → Fin n)
    (replacement : α → PureValue)
    (v : Fin n)
    (haway : ∀ i : α, address i ≠ v) :
    replaceWireValues value address replacement v = value v := by
  classical
  have hno : ¬ ∃ i : α, address i = v := by
    rintro ⟨i, hi⟩
    exact haway i hi
  simp [replaceWireValues, hno]

/-- Satisfaction of a gate survives changing wire values only away
from that gate's named input and output ports. -/
theorem PureGate.isSatisfied_replaceWireValues_away
    {n : ℕ} {α : Type*}
    (gate : PureGate n)
    (value : Fin n → PureValue)
    (address : α → Fin n)
    (replacement : α → PureValue)
    (haway : ∀ i v,
      v ∈ gate.inputs ∪ gate.outputs → address i ≠ v) :
    gate.IsSatisfied
      (replaceWireValues value address replacement) ↔
      gate.IsSatisfied value := by
  apply gate.isSatisfied_congr_support
  intro v hv
  exact replaceWireValues_away value address replacement v
    (fun i => haway i v hv)

end FairDivision.FE.Hardness
