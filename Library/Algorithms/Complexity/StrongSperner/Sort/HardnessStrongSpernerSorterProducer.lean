import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerLabelWireDistinct
import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitParallelSorterPorts
import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitComparatorOutputTags

/-!
# Producer promise for the concrete FE label-and-sorter stage

The free-root, PURIFY, and Boolean label stage already has one producer
per wire. The parallel sorter constructor appends pairwise distinct
fresh wires, with one five-gate comparator block per network step.
This proves the same one-producer promise for the entire preliminary
source circuit before selected-rank feedback.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Every actual gate in the concrete preliminary sorter stage has
distinct named ports. -/
theorem freePurifyStrongSpernerSorter_locallyWellFormed
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) :
    ∀ g, ((freePurifyStrongSpernerSorterCircuit C hM q).gate g).WellFormed := by
  exact parallelSorterRawCircuit_locallyWellFormed
    (C.labelStageWires_pos q)
    (freePurifyStrongSpernerCircuit C hM q)
    (freePurifyStrongSpernerCircuit_producerWellFormed
      C hM q).1
    (C.labelStageOutputWireAt hM)
    (C.labelStageOutputWireAt_injective hM)

/-- The full preliminary FE source array has a unique producing gate
for every old and fresh wire. -/
theorem freePurifyStrongSpernerSorter_producerWellFormed
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) :
    (freePurifyStrongSpernerSorterCircuit C hM q).ProducerWellFormed := by
  exact parallelSorterRawCircuit_producerWellFormed_of_ports
    (C.labelStageWires_pos q)
    (freePurifyStrongSpernerCircuit C hM q)
    (freePurifyStrongSpernerCircuit_producerWellFormed C hM q)
    (C.labelStageOutputWireAt hM)
    (freePurifyStrongSpernerSorter_locallyWellFormed C hM)
    (parallelSorterRawCircuit_new_outputs
      (C.labelStageWires_pos q)
      (freePurifyStrongSpernerCircuit C hM q)
      (C.labelStageOutputWireAt hM))

end FairDivision.FE.Hardness
