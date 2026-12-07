import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitBoolConstantBase
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitPurifyChainArrayProducer
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod

/-!
# Finite free-root base for the manuscript's unary array

One two-NOT cycle supplies each unary root wire. A cycle permits either
pure bit and also permits garbage, matching the simultaneous-constraint
source relation. The already constructed closed constant gadget supplies
zero and one. The following concrete array has exactly one producer
for every wire; the PURIFY chains attach to the named root outputs.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Constructive tag code for the twelve constant-gadget wires and
two cycle wires per unary input. -/
def freeRootWireCode (N M : ℕ) :
    (Fin 12 ⊕ ((Fin N × Fin M) × Bool)) ≃
      Fin (12 + (N * M) * 2) :=
  (Equiv.sumCongr (Equiv.refl (Fin 12))
    ((Equiv.prodCongr finProdFinEquiv
      finTwoEquiv.symm).trans finProdFinEquiv)).trans
    finSumFinEquiv

/-- Constructive tag code for the eleven constant-gadget gates and
two NOT gates per unary input. -/
def freeRootGateCode (N M : ℕ) :
    (Fin 11 ⊕ ((Fin N × Fin M) × Bool)) ≃
      Fin (11 + (N * M) * 2) :=
  (Equiv.sumCongr (Equiv.refl (Fin 11))
    ((Equiv.prodCongr finProdFinEquiv
      finTwoEquiv.symm).trans finProdFinEquiv)).trans
    finSumFinEquiv

/-- The root wire selected for unary input `(i,j)`. -/
def freeUnaryRoot
    {N M : ℕ} (i : Fin N × Fin M) :
    Fin (12 + (N * M) * 2) :=
  freeRootWireCode N M (.inr (i, false))

/-- The same cycle's companion wire. -/
def freeUnaryRootCompanion
    {N M : ℕ} (i : Fin N × Fin M) :
    Fin (12 + (N * M) * 2) :=
  freeRootWireCode N M (.inr (i, true))

/-- The two global constant wires in the enlarged base. -/
def freeRootZero (N M : ℕ) : Fin (12 + (N * M) * 2) :=
  freeRootWireCode N M (.inl constantBaseZero)

def freeRootOne (N M : ℕ) : Fin (12 + (N * M) * 2) :=
  freeRootWireCode N M (.inl constantBaseOne)

/-- Actual finite gate array of all unary root cycles and the constant
gadget. -/
def freeRootBaseCircuit (N M : ℕ) :
    PureCircuit (12 + (N * M) * 2)
      (11 + (N * M) * 2) where
  gate h :=
    match (freeRootGateCode N M).symm h with
    | .inl g =>
        (constantBaseCircuit.gate g).mapWires
          (fun u => freeRootWireCode N M (.inl u))
    | .inr (i, false) =>
        .neg (freeUnaryRootCompanion i) (freeUnaryRoot i)
    | .inr (i, true) =>
        .neg (freeUnaryRoot i) (freeUnaryRootCompanion i)

/-- The two root-cycle gates occur at their exact finite addresses. -/
theorem freeRootBaseCircuit_root_gate
    {N M : ℕ} (i : Fin N × Fin M) :
    (freeRootBaseCircuit N M).gate
      (freeRootGateCode N M (.inr (i, false))) =
      .neg (freeUnaryRootCompanion i) (freeUnaryRoot i) := by
  simp [freeRootBaseCircuit]

theorem freeRootBaseCircuit_companion_gate
    {N M : ℕ} (i : Fin N × Fin M) :
    (freeRootBaseCircuit N M).gate
      (freeRootGateCode N M (.inr (i, true))) =
      .neg (freeUnaryRoot i) (freeUnaryRootCompanion i) := by
  simp [freeRootBaseCircuit]

/-- The retained gadget gate at its exact finite address. -/
theorem freeRootBaseCircuit_constant_gate
    {N M : ℕ} (g : Fin 11) :
    (freeRootBaseCircuit N M).gate
      (freeRootGateCode N M (.inl g)) =
      (constantBaseCircuit.gate g).mapWires
        (fun u => freeRootWireCode N M (.inl u)) := by
  simp [freeRootBaseCircuit]

/-- Every solution of the actual enlarged base still has the exact
zero and one constant values. -/
theorem freeRootBaseCircuit_constants
    {N M : ℕ}
    (value : Fin (12 + (N * M) * 2) → PureValue)
    (hvalue : (freeRootBaseCircuit N M).IsSolution value) :
    value (freeRootZero N M) = .zero ∧
      value (freeRootOne N M) = .one := by
  have hbase : constantBaseCircuit.IsSolution
      (fun u => value (freeRootWireCode N M (.inl u))) := by
    intro g
    have hg := hvalue (freeRootGateCode N M (.inl g))
    rw [freeRootBaseCircuit_constant_gate] at hg
    exact (PureGate.mapWires_satisfied
      (fun u => freeRootWireCode N M (.inl u))
      value (constantBaseCircuit.gate g)).mp hg
  exact constantBaseCircuit_constants
    (fun u => value (freeRootWireCode N M (.inl u))) hbase

end FairDivision.FE.Hardness
