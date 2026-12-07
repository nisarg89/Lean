import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitBoolGateSemantics
import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerCircuitSource
import Mathlib.Tactic

/-!
# From local Pure-Circuit gate gadgets to a whole Boolean circuit

A concrete source compiler will assign one distinguished Pure-Circuit
wire to each Boolean gate. The local NOT/NOR/PURIFY gadget proofs show
that a gate's distinguished wire has the right pure bit whenever all
earlier distinguished wires do. Strong induction on gate addresses then
proves the entire finite circuit evaluation, including every designated
output. The gate allocation and the per-gate premise remain construction
work; this file proves the global induction they need.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The local gate-step invariant propagates through every address of a
finite straight-line Boolean circuit. -/
theorem boolCircuit_pureGateInduction
    {inputs outputs gates wires : ℕ}
    (C : FairDivision.FE.BoolCircuit inputs outputs gates)
    (inputBits : Fin inputs → Bool)
    (wire : Fin gates → Fin wires)
    (value : Fin wires → PureValue)
    (hstep : ∀ g : Fin gates,
      (∀ j : Fin gates, j.val < g.val →
        value (wire j) = pureBit (C.evalGate inputBits j)) →
      value (wire g) = pureBit (C.evalGate inputBits g)) :
    ∀ g : Fin gates,
      value (wire g) = pureBit (C.evalGate inputBits g) := by
  have hstrong : ∀ k : ℕ, ∀ g : Fin gates, g.val = k →
      value (wire g) = pureBit (C.evalGate inputBits g) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro g hg
        apply hstep g
        intro j hj
        have hjk : j.val < k := by omega
        exact ih j.val hjk j rfl
  intro g
  exact hstrong g.val g rfl

/-- The same induction identifies every designated Boolean-circuit
output with its pure three-valued wire value. -/
theorem boolCircuit_pureOutputs
    {inputs outputs gates wires : ℕ}
    (C : FairDivision.FE.BoolCircuit inputs outputs gates)
    (inputBits : Fin inputs → Bool)
    (wire : Fin gates → Fin wires)
    (value : Fin wires → PureValue)
    (hstep : ∀ g : Fin gates,
      (∀ j : Fin gates, j.val < g.val →
        value (wire j) = pureBit (C.evalGate inputBits j)) →
      value (wire g) = pureBit (C.evalGate inputBits g)) :
    ∀ o : Fin outputs,
      value (wire (C.output o)) =
        pureBit (C.eval inputBits o) := by
  intro o
  exact boolCircuit_pureGateInduction
    C inputBits wire value hstep (C.output o)

/-- A local Pure-Circuit realization of each source-circuit gate gives
all raw StrongSperner sign bits on the represented grid point. -/
theorem StrongSpernerCircuit.rawLabels_of_pureGateSteps
    {N M gates wires : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (point : Fin N → Fin M)
    (wire : Fin gates → Fin wires)
    (value : Fin wires → PureValue)
    (hstep : ∀ g : Fin gates,
      (∀ j : Fin gates, j.val < g.val →
        value (wire j) =
          pureBit (C.circuit.evalGate
            (strongSpernerCircuitPointInput point) j)) →
      value (wire g) =
        pureBit (C.circuit.evalGate
          (strongSpernerCircuitPointInput point) g)) :
    ∀ i : Fin N,
      value (wire (C.circuit.output i)) =
        pureBit (C.rawLabel point i) := by
  intro i
  exact boolCircuit_pureOutputs C.circuit
    (strongSpernerCircuitPointInput point)
    wire value hstep i

/-- On an interior grid point, the raw source-circuit outputs also
realize the promised boundary-corrected StrongSperner labels. -/
theorem StrongSpernerCircuit.interiorLabels_of_pureGateSteps
    {N M gates wires : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (point : Fin N → Fin M)
    (hinterior : ∀ i : Fin N,
      0 < (point i).val ∧ (point i).val < M - 1)
    (wire : Fin gates → Fin wires)
    (value : Fin wires → PureValue)
    (hstep : ∀ g : Fin gates,
      (∀ j : Fin gates, j.val < g.val →
        value (wire j) =
          pureBit (C.circuit.evalGate
            (strongSpernerCircuitPointInput point) j)) →
      value (wire g) =
        pureBit (C.circuit.evalGate
          (strongSpernerCircuitPointInput point) g)) :
    ∀ i : Fin N,
      value (wire (C.circuit.output i)) =
        pureBit ((C.promisedLabel hM).label point i) := by
  intro i
  rw [C.promisedLabel_interior hM point i
    (hinterior i).1 (hinterior i).2]
  exact C.rawLabels_of_pureGateSteps point wire value hstep i

end FairDivision.FE.Hardness
