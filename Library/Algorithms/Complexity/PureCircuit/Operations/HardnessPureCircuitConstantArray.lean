import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitConstantGadget
import Mathlib.Tactic

/-!
# Finite gate array for the Pure-Circuit constant gadget

The local nine-gate proof is instantiated at eleven distinct wire
addresses. Wire `0` is the arbitrary external input; every other wire
has one producing gate. Wire `9` is forced to zero and wire `10` to one
in every solution. An explicit satisfying extension exists for each of
the three possible external input values, so the gadget does not impose
a hidden restriction on its input.

The larger StrongSperner compiler must connect the external input to a
producer and close fanout with the existing compiler.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The nine ordered gates of the open constant gadget. -/
def constantGadgetGate (g : Fin 9) : PureGate 11 :=
  if g = 0 then .purify 0 1 2
  else if g = 1 then .neg 1 3
  else if g = 2 then .neg 2 4
  else if g = 3 then .nor 1 3 5
  else if g = 4 then .nor 2 4 6
  else if g = 5 then .neg 5 7
  else if g = 6 then .neg 6 8
  else if g = 7 then .nor 7 8 9
  else .neg 9 10

/-- The finite gate table as a Pure-Circuit object. -/
def constantGadgetCircuit : PureCircuit 11 9 :=
  ⟨constantGadgetGate⟩

/-- Every named gate has distinct input and output wires. -/
theorem constantGadgetGate_wellFormed :
    ∀ g : Fin 9, (constantGadgetGate g).WellFormed := by
  intro g
  fin_cases g <;> simp [constantGadgetGate,PureGate.WellFormed]

/-- Each non-input wire is produced by exactly one of the nine gates. -/
theorem constantGadgetGate_unique_output
    (v : Fin 11) (hv : v ≠ 0) :
    ∃! g : Fin 9, v ∈ (constantGadgetGate g).outputs := by
  fin_cases v
  · exact False.elim (hv rfl)
  all_goals
    simp [ExistsUnique,Fin.exists_fin_succ,Fin.forall_fin_succ,
      constantGadgetGate,PureGate.outputs]

/-- An explicit extension for each external input value. -/
def constantGadgetAssignment (input : PureValue) :
    Fin 11 → PureValue :=
  fun i =>
    if i = 0 then input
    else if i = 1 ∨ i = 2 then
      if input = .one then .one else .zero
    else if i = 3 ∨ i = 4 then
      if input = .one then .zero else .one
    else if i = 5 ∨ i = 6 then .zero
    else if i = 7 ∨ i = 8 then .one
    else if i = 9 then .zero
    else .one

/-- The explicit assignment extends the chosen external value. -/
theorem constantGadgetAssignment_input (input : PureValue) :
    constantGadgetAssignment input 0 = input := by
  simp [constantGadgetAssignment]

/-- All nine actual gates are satisfied by the explicit extension. -/
theorem constantGadgetAssignment_satisfies
    (input : PureValue) :
    constantGadgetCircuit.IsSolution
      (constantGadgetAssignment input) := by
  intro g
  fin_cases g <;> cases input <;>
    simp [constantGadgetCircuit,constantGadgetGate,PureGate.IsSatisfied,
      PureValue.IsPure,constantGadgetAssignment]

/-- Every solution of the concrete gate table has the intended
constant outputs, even when the external input is garbage. -/
theorem constantGadgetCircuit_outputs
    (x : Fin 11 → PureValue)
    (hx : constantGadgetCircuit.IsSolution x) :
    x 9 = .zero ∧ x 10 = .one := by
  have h0 : (PureGate.purify 0 1 2).IsSatisfied x := by
    simpa [constantGadgetCircuit, constantGadgetGate] using hx 0
  have h1 : (PureGate.neg 1 3).IsSatisfied x := by
    simpa [constantGadgetCircuit, constantGadgetGate] using hx 1
  have h2 : (PureGate.neg 2 4).IsSatisfied x := by
    simpa [constantGadgetCircuit, constantGadgetGate] using hx 2
  have h3 : (PureGate.nor 1 3 5).IsSatisfied x := by
    simpa [constantGadgetCircuit, constantGadgetGate] using hx 3
  have h4 : (PureGate.nor 2 4 6).IsSatisfied x := by
    simpa [constantGadgetCircuit, constantGadgetGate] using hx 4
  have h5 : (PureGate.neg 5 7).IsSatisfied x := by
    simpa [constantGadgetCircuit, constantGadgetGate] using hx 5
  have h6 : (PureGate.neg 6 8).IsSatisfied x := by
    simpa [constantGadgetCircuit, constantGadgetGate] using hx 6
  have h7 : (PureGate.nor 7 8 9).IsSatisfied x := by
    simpa [constantGadgetCircuit, constantGadgetGate] using hx 7
  have h8 : (PureGate.neg 9 10).IsSatisfied x := by
    simpa [constantGadgetCircuit, constantGadgetGate] using hx 8
  exact pureCircuitConstantPair_of_purify x
    0 1 2 3 4 5 6 7 8 9 10
    h0 h1 h2 h3 h4 h5 h6 h7 h8

end FairDivision.FE.Hardness
