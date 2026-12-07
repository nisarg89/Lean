import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitBoolBlockProducer

/-!
# Support of a wire-renamed Pure-Circuit gate

Every input and output port of a renamed gate is the image of the
corresponding original port. This makes companion-wire privacy
composable through the nested tagged array constructors.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Wire renaming maps the gate's input support exactly. -/
theorem PureGate.mapWires_inputs
    {n m : ℕ}
    (f : Fin n → Fin m)
    (gate : PureGate n) :
    (gate.mapWires f).inputs = gate.inputs.image f := by
  cases gate <;>
    simp [PureGate.mapWires, PureGate.inputs,
      Finset.image_insert, Finset.image_singleton]

/-- Wire renaming maps the union of read and written ports exactly. -/
theorem PureGate.mapWires_support
    {n m : ℕ}
    (f : Fin n → Fin m)
    (gate : PureGate n) :
    (gate.mapWires f).inputs ∪
      (gate.mapWires f).outputs =
    (gate.inputs ∪ gate.outputs).image f := by
  rw [gate.mapWires_inputs, gate.mapWires_outputs]
  simp only [Finset.image_union]

/-- Membership in the support of an embedded old gate identifies an
original support wire with the embedded wire. -/
theorem PureGate.mem_mapWires_support_iff
    {n m : ℕ}
    (f : Fin n → Fin m)
    (hf : Function.Injective f)
    (gate : PureGate n)
    (v : Fin n) :
    f v ∈ (gate.mapWires f).inputs ∪
      (gate.mapWires f).outputs ↔
    v ∈ gate.inputs ∪ gate.outputs := by
  rw [gate.mapWires_support]
  constructor
  · intro h
    obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp h
    have hsame : u = v := hf huv
    subst u
    exact hu
  · intro h
    exact Finset.mem_image.mpr ⟨v, h, rfl⟩

end FairDivision.FE.Hardness
