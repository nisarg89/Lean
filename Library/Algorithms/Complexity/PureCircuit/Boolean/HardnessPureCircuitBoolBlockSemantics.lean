import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitBoolBlockArray
import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitBooleanCircuitInduction

/-!
# Semantic correctness of the concrete Boolean block array

The proof reads the actual nine gate entries of each block from a
satisfying assignment, proves one gate result from its earlier Boolean
gate results, then uses strong induction over source gate addresses.
The base circuit is only required to furnish pure input bits and the
zero/one wires.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A local Boolean block reads only earlier source gates when the
source circuit is well scoped. -/
theorem boolGateReads_lt_of_wellScoped
    {inputs gates : ℕ}
    (g : Fin gates)
    (gate : FairDivision.FE.BoolGate inputs gates)
    (hscope : gate.WellScoped g)
    (j : Fin gates)
    (hread : boolGateReads gate j) : j.val < g.val := by
  cases gate with
  | input k =>
      exact False.elim hread
  | constant b =>
      exact False.elim hread
  | negate k =>
      have hj : j = k := hread
      subst j
      exact hscope
  | conj k l =>
      rcases hread with rfl | rfl
      · exact hscope.1
      · exact hscope.2
  | disj k l =>
      rcases hread with rfl | rfl
      · exact hscope.1
      · exact hscope.2
  | exclusiveOr k l =>
      rcases hread with rfl | rfl
      · exact hscope.1
      · exact hscope.2

/-- One concrete block computes its source gate, using only the
inductively established values of earlier blocks. -/
theorem boolBlockRawCircuit_gateStep
    {inputs outputs boolGates baseWires baseGates : ℕ}
    (base : PureCircuit baseWires baseGates)
    (C : FairDivision.FE.BoolCircuit inputs outputs boolGates)
    (hscoped : C.WellScoped)
    (input : Fin inputs → Fin baseWires)
    (zero one : Fin baseWires)
    (value : Fin (baseWires + boolGates * 9) → PureValue)
    (inputBits : Fin inputs → Bool)
    (hvalue : (boolBlockRawCircuit base C input zero one).IsSolution value)
    (hinput : ∀ j, value (boolBlockWireCode baseWires boolGates
        (.inl (input j))) = pureBit (inputBits j))
    (hzero : value (boolBlockWireCode baseWires boolGates
        (.inl zero)) = .zero)
    (hone : value (boolBlockWireCode baseWires boolGates
        (.inl one)) = .one)
    (g : Fin boolGates)
    (hprevious : ∀ j : Fin boolGates, j.val < g.val →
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
    hzero hone (fun j _ => hinput j)
    (by
      intro j hj
      exact hprevious j
        (boolGateReads_lt_of_wellScoped g (C.gate g)
          (hscoped g) j (by simpa only [hgate] using hj)))
    (by
      intro slot
      simpa only [hgate] using
        boolBlockRawCircuit_block_satisfied base C
          input zero one value hvalue g slot)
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

/-- Every designated Boolean output in a solution to the concrete
expanded Pure-Circuit is the intended pure Boolean bit. -/
theorem boolBlockRawCircuit_outputs
    {inputs outputs boolGates baseWires baseGates : ℕ}
    (base : PureCircuit baseWires baseGates)
    (C : FairDivision.FE.BoolCircuit inputs outputs boolGates)
    (hscoped : C.WellScoped)
    (input : Fin inputs → Fin baseWires)
    (zero one : Fin baseWires)
    (value : Fin (baseWires + boolGates * 9) → PureValue)
    (inputBits : Fin inputs → Bool)
    (hvalue : (boolBlockRawCircuit base C input zero one).IsSolution value)
    (hinput : ∀ j, value (boolBlockWireCode baseWires boolGates
        (.inl (input j))) = pureBit (inputBits j))
    (hzero : value (boolBlockWireCode baseWires boolGates
        (.inl zero)) = .zero)
    (hone : value (boolBlockWireCode baseWires boolGates
        (.inl one)) = .one) :
    ∀ o : Fin outputs,
      value (boolBlockGateWire C (C.output o)) =
        pureBit (C.eval inputBits o) := by
  exact boolCircuit_pureOutputs C inputBits
    (boolBlockGateWire C) value
    (boolBlockRawCircuit_gateStep base C hscoped input zero one
      value inputBits hvalue hinput hzero hone)

end FairDivision.FE.Hardness
