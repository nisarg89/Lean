import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitBoolBlockSemantics
import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitConstantArray
import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitProducerWellFormed
import Mathlib.Tactic

/-!
# Closed producer base for the Boolean block array

Two NOT gates form an unconstrained two-wire cycle. Its first wire is
fed to the nine-gate constant gadget. The gadget forces two named
constant wires to zero and one in every solution, independently of the
value on the cycle. Every one of the twelve wires has exactly one
producer.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Embed the eleven local constant-gadget wires into twelve global
wires, identifying its external input with cycle wire zero. -/
def constantBaseWire (u : Fin 11) : Fin 12 :=
  if u = 0 then 0 else u.succ

/-- The two cycle gates followed by the nine concrete gadget gates. -/
def constantBaseGate (h : Fin 11) : PureGate 12 :=
  match finSumFinEquiv.symm h with
  | .inl t => if t = 0 then .neg 1 0 else .neg 0 1
  | .inr g => (constantGadgetGate g).mapWires constantBaseWire

/-- The raw source that furnishes the two constant wires. -/
def constantBaseCircuit : PureCircuit 12 11 :=
  ⟨constantBaseGate⟩

/-- The fixed addresses of the two constant outputs. -/
def constantBaseZero : Fin 12 := constantBaseWire 9

def constantBaseOne : Fin 12 := constantBaseWire 10

/-- Every solution to the base circuit satisfies the embedded gadget. -/
theorem constantBaseCircuit_gadget_solution
    (value : Fin 12 → PureValue)
    (hvalue : constantBaseCircuit.IsSolution value) :
    constantGadgetCircuit.IsSolution
      (fun u => value (constantBaseWire u)) := by
  intro g
  have hg := hvalue (finSumFinEquiv (.inr g))
  change (constantBaseGate (finSumFinEquiv (.inr g))).IsSatisfied
    value at hg
  simpa [constantBaseGate, constantGadgetCircuit,
    PureGate.mapWires_satisfied] using hg

/-- The actual base gate table forces both Boolean constants. -/
theorem constantBaseCircuit_constants
    (value : Fin 12 → PureValue)
    (hvalue : constantBaseCircuit.IsSolution value) :
    value constantBaseZero = .zero ∧
      value constantBaseOne = .one := by
  exact constantGadgetCircuit_outputs
    (fun u => value (constantBaseWire u))
    (constantBaseCircuit_gadget_solution value hvalue)

/-- The fixed base table meets the local and unique-producer conditions
needed by the existing fanout compiler. -/
theorem constantBaseCircuit_producerWellFormed :
    constantBaseCircuit.ProducerWellFormed := by
  constructor
  · intro g
    fin_cases g <;>
      simp [constantBaseCircuit, constantBaseGate, finSumFinEquiv,
        Fin.addCases, constantGadgetGate, constantBaseWire,
        PureGate.mapWires, PureGate.WellFormed]
  · intro v
    fin_cases v <;>
      simp [ExistsUnique, Fin.exists_fin_succ, Fin.forall_fin_succ,
        constantBaseCircuit, constantBaseGate, finSumFinEquiv,
        Fin.addCases, constantGadgetGate, constantBaseWire,
        PureGate.mapWires, PureGate.outputs]

/-- One explicit solution, showing that the closed base circuit does
not hide a contradiction. -/
def constantBaseAssignment : Fin 12 → PureValue :=
  fun u =>
    if u = 1 ∨ u = 4 ∨ u = 5 ∨ u = 8 ∨ u = 9 ∨ u = 11
    then .one else .zero

/-- The concrete assignment satisfies all eleven base gates. -/
theorem constantBaseAssignment_solution :
    constantBaseCircuit.IsSolution constantBaseAssignment := by
  intro g
  fin_cases g <;>
    simp [constantBaseCircuit, constantBaseGate, finSumFinEquiv,
      Fin.addCases, constantGadgetGate, constantBaseWire,
      PureGate.mapWires, PureGate.IsSatisfied, PureValue.IsPure,
      constantBaseAssignment]

/-- Any solution of an expanded Boolean block array restricts to a
solution of the eleven-gate constant base. -/
theorem boolBlockRawCircuit_constantBase_solution
    {inputs outputs boolGates : ℕ}
    (C : FairDivision.FE.BoolCircuit inputs outputs boolGates)
    (input : Fin inputs → Fin 12)
    (value : Fin (12 + boolGates * 9) → PureValue)
    (hvalue : (boolBlockRawCircuit constantBaseCircuit C input
      constantBaseZero constantBaseOne).IsSolution value) :
    constantBaseCircuit.IsSolution
      (fun u => value (boolBlockWireCode 12 boolGates (.inl u))) := by
  intro g
  have hg := hvalue (boolBlockGateCode 11 boolGates (.inl g))
  rw [boolBlockRawCircuit_base_gate] at hg
  exact (PureGate.mapWires_satisfied
    (fun u => boolBlockWireCode 12 boolGates (.inl u))
    value (constantBaseCircuit.gate g)).mp hg

/-- Consequently, every expanded-array solution has the exact
constant values required by the nine-gate Boolean blocks. -/
theorem boolBlockRawCircuit_constantBase_outputs
    {inputs outputs boolGates : ℕ}
    (C : FairDivision.FE.BoolCircuit inputs outputs boolGates)
    (input : Fin inputs → Fin 12)
    (value : Fin (12 + boolGates * 9) → PureValue)
    (hvalue : (boolBlockRawCircuit constantBaseCircuit C input
      constantBaseZero constantBaseOne).IsSolution value) :
    value (boolBlockWireCode 12 boolGates (.inl constantBaseZero)) = .zero ∧
    value (boolBlockWireCode 12 boolGates (.inl constantBaseOne)) = .one := by
  exact constantBaseCircuit_constants
    (fun u => value (boolBlockWireCode 12 boolGates (.inl u)))
    (boolBlockRawCircuit_constantBase_solution C input value hvalue)

end FairDivision.FE.Hardness
