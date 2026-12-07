import Algorithms.Complexity.StrongSperner.Feedback.HardnessStrongSpernerFeedbackRootGate
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterProducer
import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitSorterFinalFreshness

/-!
# Producer promise of the final StrongSperner feedback circuit

A Boolean label output is a fresh Boolean-block wire, while every
original unary companion is an old base wire. The sorter can output
only an initial label wire or a fresh comparator wire, so its selected
wire is distinct from that companion. Every changed NOT gate therefore
remains locally well formed. Its output wire is unchanged, preserving
all unique producers.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- An actual label output of any purified copy cannot equal an old
unary companion wire of the label stage. -/
theorem StrongSpernerCircuit.labelOutput_ne_companion
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (coordinate : Fin N)
    (copy : Fin (q + 1))
    (root : Fin N × Fin M) :
    C.labelStageOutputWireAt hM coordinate copy ≠
      feedbackCompanionWire C root := by
  intro heq
  let P := parallelBoolCircuit (q + 1)
    (C.unaryCorrectedLabelCircuit hM)
  obtain ⟨slot, hslot⟩ :=
    boolBlockGateWire_tag
      (baseWires :=
        (12 + (N * M) * 2) + (N * M) * (q * 2))
      P (P.output (finProdFinEquiv (copy, coordinate)))
  have tagged := hslot.symm.trans heq
  unfold feedbackCompanionWire at tagged
  have htag := (boolBlockWireCode
    ((12 + (N * M) * 2) + (N * M) * (q * 2))
    ((q + 1) * C.correctedUnaryGates)).injective tagged
  cases htag

/-- No selected sorter wire can coincide with any original unary
companion wire. -/
theorem StrongSpernerCircuit.sortedLabelWire_ne_companion
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (coordinate : Fin N)
    (rank : Fin (q + 1))
    (root : Fin N × Fin M) :
    C.sortedLabelWire hM coordinate rank ≠
      C.feedbackCompanion root := by
  exact parallelSorterFinalWire_ne_old
    (C.labelStageWires_pos q)
    (C.labelStageOutputWireAt hM)
    coordinate (feedbackCompanionWire C root)
    (fun copy => C.labelOutput_ne_companion
      hM coordinate copy root)
    rank

/-- Every replacement NOT gate keeps distinct input and output
ports. -/
theorem StrongSpernerCircuit.feedbackReplacement_wellFormed
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (rank : Fin N × Fin M → Fin (q + 1))
    (i : Fin N × Fin M) :
    (C.feedbackReplacement hM rank i).WellFormed :=
  C.sortedLabelWire_ne_companion hM i.1 (rank i) i

/-- The actual feedback circuit retains the one-producer promise
required by the manuscript's fanout reduction. -/
theorem strongSpernerFeedbackCircuit_producerWellFormed
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (rank : Fin N × Fin M → Fin (q + 1)) :
    (strongSpernerFeedbackCircuit C hM rank).ProducerWellFormed := by
  apply (freePurifyStrongSpernerSorterCircuit C hM q).replaceGates_producerWellFormed
      C.feedbackGateAddress
      (C.feedbackReplacement hM rank)
      C.feedbackGateAddress_injective
      (freePurifyStrongSpernerSorter_producerWellFormed C hM)
  · intro i
    exact C.feedbackReplacement_wellFormed hM rank i
  · intro i
    rw [freePurifyStrongSpernerSorter_companion_gate C hM i]
    rfl

end FairDivision.FE.Hardness
