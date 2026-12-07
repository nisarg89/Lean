import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterAssembly
import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitBoolBlockArrayWF

/-!
# Distinct initial label wires in every coordinate sorter

Boolean gates in different copies receive different product tags.
The nine-wire Pure-Circuit block preserves the Boolean-gate tag of its
selected output wire. Therefore the copies supplied to each sorter
have pairwise distinct actual source wires.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Selected Pure-Circuit output wires of distinct Boolean gates
retain distinct Boolean-gate tags. -/
theorem boolBlockGateWire_injective
    {inputs outputs boolGates baseWires : ℕ}
    (B : FairDivision.FE.BoolCircuit inputs outputs boolGates) :
    Function.Injective
      (boolBlockGateWire (baseWires := baseWires) B) := by
  intro a b hab
  obtain ⟨sa, ha⟩ :=
    boolBlockGateWire_tag (baseWires := baseWires) B a
  obtain ⟨sb, hb⟩ :=
    boolBlockGateWire_tag (baseWires := baseWires) B b
  rw [ha, hb] at hab
  have htag := (boolBlockWireCode baseWires boolGates).injective hab
  exact congrArg Prod.fst (Sum.inr.inj htag)

/-- For a fixed coordinate, the actual corrected label wires of
different purified copies are distinct. -/
theorem StrongSpernerCircuit.labelStageOutputWireAt_injective
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (coordinate : Fin N) :
    Function.Injective
      (C.labelStageOutputWireAt (q := q) hM coordinate) := by
  intro a b hab
  let P := parallelBoolCircuit (q + 1)
    (C.unaryCorrectedLabelCircuit hM)
  have hgate :
      P.output (finProdFinEquiv (a, coordinate)) =
      P.output (finProdFinEquiv (b, coordinate)) :=
    boolBlockGateWire_injective P hab
  rw [parallelBoolCircuit_output,
    parallelBoolCircuit_output] at hgate
  have hpair := finProdFinEquiv.injective hgate
  exact congrArg Prod.fst hpair

end FairDivision.FE.Hardness
