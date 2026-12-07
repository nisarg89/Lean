import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerLabelCompanionPrivacy
import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitSorterCompanionPrivacy
import Algorithms.Complexity.StrongSperner.Feedback.HardnessStrongSpernerFeedbackRepairTransfer

/-!
# Semantic bridge from final feedback to preliminary labels and sorters

The nested free-root, PURIFY, Boolean-block, and parallel-sorter arrays
preserve companion privacy. The generic repair transfer therefore
applies to every satisfying assignment of the final feedback circuit.
Existing concrete good-copy, label, and sorting lemmas can then be
used on its repaired assignment; roots, labels, and sorted wires keep
their original values.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- In the actual preliminary label-and-sorter array, each old
companion wire occurs only in the two gates of its original cycle. -/
theorem freePurifyStrongSpernerSorter_companion_private
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (i : Fin N × Fin M)
    (g : Fin (C.labelStageGates q +
      (N * paperSorterSteps (q + 1)) * 5))
    (hmem : C.feedbackCompanion i ∈
      ((freePurifyStrongSpernerSorterCircuit C hM q).gate g).inputs ∪
      ((freePurifyStrongSpernerSorterCircuit C hM q).gate g).outputs) :
    g = C.feedbackRootSorterGateAddress i ∨
      g = C.feedbackGateAddress i := by
  exact parallelSorterRawCircuit_companion_private
    (C.labelStageWires_pos q)
    (freePurifyStrongSpernerCircuit C hM q)
    (C.labelStageOutputWireAt hM)
    (feedbackCompanionWire C)
    (feedbackRootGateAddress C)
    (feedbackCompanionGateAddress C)
    (fun j old hj =>
      freePurifyStrongSperner_companion_private
        C hM j old hj)
    (fun j coordinate copy =>
      C.labelOutput_ne_companion hM coordinate copy j)
    i g hmem

/-- Every non-cycle gate in the actual preliminary circuit avoids
every old companion wire. -/
theorem freePurifyStrongSpernerSorter_other_gate_avoids_companion
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (g : Fin (C.labelStageGates q +
      (N * paperSorterSteps (q + 1)) * 5))
    (hawayComp : ∀ i, C.feedbackGateAddress i ≠ g)
    (hawayRoot : ∀ i, C.feedbackRootSorterGateAddress i ≠ g)
    (i : Fin N × Fin M) :
    C.feedbackCompanion i ∉
      ((freePurifyStrongSpernerSorterCircuit C hM q).gate g).inputs ∪
      ((freePurifyStrongSpernerSorterCircuit C hM q).gate g).outputs := by
  intro hmem
  rcases freePurifyStrongSpernerSorter_companion_private
    C hM i g hmem with hroot | hcomp
  · exact hawayRoot i hroot.symm
  · exact hawayComp i hcomp.symm

/-- Every final feedback solution has a repaired companion assignment
that satisfies every gate of the original label-and-sorter array. -/
theorem strongSpernerFeedbackCircuit_repaired_base_solution
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (rank : Fin N × Fin M → Fin (q + 1))
    (value : Fin (C.labelStageWires q +
      (N * paperSorterSteps (q + 1)) * 5) → PureValue)
    (hvalue : (strongSpernerFeedbackCircuit
      C hM rank).IsSolution value) :
    (freePurifyStrongSpernerSorterCircuit C hM q).IsSolution (C.repairedSorterValue value) := by
  exact strongSpernerFeedbackCircuit_repaired_base_solution_of_private
    C hM rank
    (freePurifyStrongSpernerSorter_other_gate_avoids_companion C hM)
    value hvalue

end FairDivision.FE.Hardness
