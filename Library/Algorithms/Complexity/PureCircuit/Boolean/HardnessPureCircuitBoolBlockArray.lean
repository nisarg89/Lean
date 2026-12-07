import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitBoolBlock
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod

/-!
# Constructive array of Boolean-simulation Pure-Circuit blocks

This array retains every gate of an arbitrary base Pure-Circuit and adds
nine actual Pure-Circuit gates per Boolean gate. Disjoint sum/product tags
are encoded by constructive finite equivalences. A separate semantic
module uses these exact gate addresses to prove the simulated outputs.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Map every named wire of a Pure-Circuit gate through a finite address
map. The map need only be injective when local well-formedness is used. -/
def PureGate.mapWires {n m : ℕ}
    (f : Fin n → Fin m) : PureGate n → PureGate m
  | .neg u v => .neg (f u) (f v)
  | .nor u v w => .nor (f u) (f v) (f w)
  | .purify u v w => .purify (f u) (f v) (f w)

/-- Gate semantics commute exactly with renaming the wires. -/
theorem PureGate.mapWires_satisfied {n m : ℕ}
    (f : Fin n → Fin m) (x : Fin m → PureValue)
    (gate : PureGate n) :
    (gate.mapWires f).IsSatisfied x ↔
      gate.IsSatisfied (fun u => x (f u)) := by
  cases gate <;> rfl

/-- A constructive encoding of base wires and nine fresh wires per
Boolean gate. -/
def boolBlockWireCode (baseWires boolGates : ℕ) :
    (Fin baseWires ⊕ (Fin boolGates × Fin 9)) ≃
      Fin (baseWires + boolGates * 9) :=
  (Equiv.sumCongr (Equiv.refl (Fin baseWires))
    finProdFinEquiv).trans finSumFinEquiv

/-- A constructive encoding of base gates and nine new gates per
Boolean gate. -/
def boolBlockGateCode (baseGates boolGates : ℕ) :
    (Fin baseGates ⊕ (Fin boolGates × Fin 9)) ≃
      Fin (baseGates + boolGates * 9) :=
  (Equiv.sumCongr (Equiv.refl (Fin baseGates))
    finProdFinEquiv).trans finSumFinEquiv

/-- The selected output wire of Boolean gate `g` in the expanded array. -/
def boolBlockGateWire
    {inputs outputs boolGates baseWires : ℕ}
    (C : FairDivision.FE.BoolCircuit inputs outputs boolGates)
    (g : Fin boolGates) :
    Fin (baseWires + boolGates * 9) :=
  boolGateBlockOutput (C.gate g)
    (fun slot => boolBlockWireCode baseWires boolGates (.inr (g, slot)))

/-- The actual finite Pure-Circuit gate array, before fanout closure.
The base circuit supplies the input wires and constant gadget. -/
def boolBlockRawCircuit
    {inputs outputs boolGates baseWires baseGates : ℕ}
    (base : PureCircuit baseWires baseGates)
    (C : FairDivision.FE.BoolCircuit inputs outputs boolGates)
    (input : Fin inputs → Fin baseWires)
    (zero one : Fin baseWires) :
    PureCircuit (baseWires + boolGates * 9)
      (baseGates + boolGates * 9) where
  gate h :=
    match (boolBlockGateCode baseGates boolGates).symm h with
    | .inl q =>
        (base.gate q).mapWires
          (fun u => boolBlockWireCode baseWires boolGates (.inl u))
    | .inr (g, slot) =>
        boolGateBlock (C.gate g)
          (fun j => boolBlockWireCode baseWires boolGates (.inl (input j)))
          (boolBlockGateWire C)
          (boolBlockWireCode baseWires boolGates (.inl zero))
          (boolBlockWireCode baseWires boolGates (.inl one))
          (fun t => boolBlockWireCode baseWires boolGates (.inr (g, t)))
          slot

/-- The base gates occur unchanged up to their explicit wire renaming. -/
theorem boolBlockRawCircuit_base_gate
    {inputs outputs boolGates baseWires baseGates : ℕ}
    (base : PureCircuit baseWires baseGates)
    (C : FairDivision.FE.BoolCircuit inputs outputs boolGates)
    (input : Fin inputs → Fin baseWires)
    (zero one : Fin baseWires)
    (q : Fin baseGates) :
    (boolBlockRawCircuit base C input zero one).gate
        (boolBlockGateCode baseGates boolGates (.inl q)) =
      (base.gate q).mapWires
        (fun u => boolBlockWireCode baseWires boolGates (.inl u)) := by
  simp [boolBlockRawCircuit]

/-- Every Boolean block gate occurs at its named finite address. -/
theorem boolBlockRawCircuit_block_gate
    {inputs outputs boolGates baseWires baseGates : ℕ}
    (base : PureCircuit baseWires baseGates)
    (C : FairDivision.FE.BoolCircuit inputs outputs boolGates)
    (input : Fin inputs → Fin baseWires)
    (zero one : Fin baseWires)
    (g : Fin boolGates) (slot : Fin 9) :
    (boolBlockRawCircuit base C input zero one).gate
        (boolBlockGateCode baseGates boolGates (.inr (g, slot))) =
      boolGateBlock (C.gate g)
        (fun j => boolBlockWireCode baseWires boolGates (.inl (input j)))
        (boolBlockGateWire C)
        (boolBlockWireCode baseWires boolGates (.inl zero))
        (boolBlockWireCode baseWires boolGates (.inl one))
        (fun t => boolBlockWireCode baseWires boolGates (.inr (g, t)))
        slot := by
  simp [boolBlockRawCircuit]

/-- Any solution to the array satisfies each of the concrete nine local
gates, with no abstract gadget premise. -/
theorem boolBlockRawCircuit_block_satisfied
    {inputs outputs boolGates baseWires baseGates : ℕ}
    (base : PureCircuit baseWires baseGates)
    (C : FairDivision.FE.BoolCircuit inputs outputs boolGates)
    (input : Fin inputs → Fin baseWires)
    (zero one : Fin baseWires)
    (value : Fin (baseWires + boolGates * 9) → PureValue)
    (hvalue : (boolBlockRawCircuit base C input zero one).IsSolution value)
    (g : Fin boolGates) (slot : Fin 9) :
    (boolGateBlock (C.gate g)
      (fun j => boolBlockWireCode baseWires boolGates (.inl (input j)))
      (boolBlockGateWire C)
      (boolBlockWireCode baseWires boolGates (.inl zero))
      (boolBlockWireCode baseWires boolGates (.inl one))
      (fun t => boolBlockWireCode baseWires boolGates (.inr (g, t)))
      slot).IsSatisfied value := by
  simpa [boolBlockRawCircuit_block_gate] using
    hvalue (boolBlockGateCode baseGates boolGates (.inr (g, slot)))

end FairDivision.FE.Hardness
