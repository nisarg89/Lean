import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitBoolBlockSemantics

/-!
# A one-gate semantic step with local hypotheses only

The semantic step for one actual nine-gate block requires purity only
on the one input or the two earlier outputs actually read by that
Boolean gate. This form is essential for the manuscript's good-copy
argument: other copies may contain garbage.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Local block correctness from the exact gates of the array, with
hypotheses only for this source gate's referenced wires. -/
theorem boolBlockRawCircuit_gateStep_local
    {inputs outputs boolGates baseWires baseGates : ℕ}
    (base : PureCircuit baseWires baseGates)
    (C : FairDivision.FE.BoolCircuit inputs outputs boolGates)
    (hscoped : C.WellScoped)
    (input : Fin inputs → Fin baseWires)
    (zero one : Fin baseWires)
    (value : Fin (baseWires + boolGates * 9) → PureValue)
    (inputBits : Fin inputs → Bool)
    (hvalue : (boolBlockRawCircuit base C input zero one).IsSolution value)
    (hzero : value (boolBlockWireCode baseWires boolGates
      (.inl zero)) = .zero)
    (hone : value (boolBlockWireCode baseWires boolGates
      (.inl one)) = .one)
    (g : Fin boolGates)
    (hinput : ∀ j,
      boolGateUsesInput (C.gate g) j →
        value (boolBlockWireCode baseWires boolGates
          (.inl (input j))) = pureBit (inputBits j))
    (hprevious : ∀ j,
      boolGateReads (C.gate g) j →
        value (boolBlockGateWire C j) =
          pureBit (C.evalGate inputBits j)) :
    value (boolBlockGateWire C g) =
      pureBit (C.evalGate inputBits g) := by
  let out : Fin 9 → Fin (baseWires + boolGates * 9) :=
    fun slot => boolBlockWireCode baseWires boolGates (.inr (g, slot))
  have hblock
      (gate : FairDivision.FE.BoolGate inputs boolGates)
      (hgate : C.gate g = gate) :=
    boolGateBlock_output gate
    (fun j => boolBlockWireCode baseWires boolGates (.inl (input j)))
    (boolBlockGateWire C)
    (boolBlockWireCode baseWires boolGates (.inl zero))
    (boolBlockWireCode baseWires boolGates (.inl one))
    out value inputBits (fun j => C.evalGate inputBits j)
    hzero hone
    (by simpa only [hgate] using hinput)
    (by simpa only [hgate] using hprevious)
    (by
      intro slot
      simpa only [hgate] using
        boolBlockRawCircuit_block_satisfied
          base C input zero one value hvalue g slot)
  change value (boolGateBlockOutput (C.gate g) out) =
    pureBit (C.evalGate inputBits g)
  conv_rhs => rw [FairDivision.FE.BoolCircuit.evalGate]
  cases hgate : C.gate g with
  | input j =>
      exact hblock (.input j) hgate
  | constant b =>
      exact hblock (.constant b) hgate
  | negate j =>
      have hj : j.val < g.val := by
        simpa [FairDivision.FE.BoolGate.WellScoped,
          hgate] using hscoped g
      simpa only [dite_eq_left hj, ite_eq_left hj] using hblock (.negate j) hgate
  | conj j k =>
      have hjk : j.val < g.val ∧ k.val < g.val := by
        simpa [FairDivision.FE.BoolGate.WellScoped,
          hgate] using hscoped g
      simpa only [dite_eq_left hjk.1, dite_eq_left hjk.2,
        ite_eq_left hjk.1, ite_eq_left hjk.2] using hblock (.conj j k) hgate
  | disj j k =>
      have hjk : j.val < g.val ∧ k.val < g.val := by
        simpa [FairDivision.FE.BoolGate.WellScoped,
          hgate] using hscoped g
      simpa only [dite_eq_left hjk.1, dite_eq_left hjk.2,
        ite_eq_left hjk.1, ite_eq_left hjk.2] using hblock (.disj j k) hgate
  | exclusiveOr j k =>
      have hjk : j.val < g.val ∧ k.val < g.val := by
        simpa [FairDivision.FE.BoolGate.WellScoped,
          hgate] using hscoped g
      simpa only [dite_eq_left hjk.1, dite_eq_left hjk.2,
        ite_eq_left hjk.1, ite_eq_left hjk.2] using hblock (.exclusiveOr j k) hgate

end FairDivision.FE.Hardness
