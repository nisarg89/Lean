import Algorithms.Complexity.StrongSperner.Feedback.HardnessStrongSpernerFeedbackRepairValues
import Algorithms.Complexity.PureCircuit.Representation.HardnessPureCircuitFiniteValueReplacement

/-!
# Transferring final feedback solutions to the preliminary circuit

After changing only companion values, the old two-NOT cycles are
satisfied. Every other gate is unchanged in the final circuit and
does not mention a companion wire. This theorem packages the transfer
around the exact finite support invariant needed from the nested
free-root, PURIFY, Boolean, and sorter arrays.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- If no non-cycle gate mentions a companion wire, repairing the
companion values turns every final feedback solution into a solution
of the entire preliminary label-and-sorter circuit. -/
theorem strongSpernerFeedbackCircuit_repaired_base_solution_of_private
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (rank : Fin N × Fin M → Fin (q + 1))
    (hprivate : ∀ g : Fin (C.labelStageGates q +
        (N * paperSorterSteps (q + 1)) * 5),
      (∀ i, C.feedbackGateAddress i ≠ g) →
      (∀ i, C.feedbackRootSorterGateAddress i ≠ g) →
      ∀ i, C.feedbackCompanion i ∉
        ((freePurifyStrongSpernerSorterCircuit C hM q).gate g).inputs ∪
        ((freePurifyStrongSpernerSorterCircuit C hM q).gate g).outputs)
    (value : Fin (C.labelStageWires q +
      (N * paperSorterSteps (q + 1)) * 5) → PureValue)
    (hvalue : (strongSpernerFeedbackCircuit
      C hM rank).IsSolution value) :
    (freePurifyStrongSpernerSorterCircuit C hM q).IsSolution (C.repairedSorterValue value) := by
  let base := freePurifyStrongSpernerSorterCircuit C hM q
  intro g
  by_cases hcomp : ∃ i : Fin N × Fin M,
      C.feedbackGateAddress i = g
  · obtain ⟨i, hi⟩ := hcomp
    subst g
    rw [freePurifyStrongSpernerSorter_companion_gate]
    exact (C.repairedSorterValue_cycle value i).1
  by_cases hroot : ∃ i : Fin N × Fin M,
      C.feedbackRootSorterGateAddress i = g
  · obtain ⟨i, hi⟩ := hroot
    subst g
    rw [freePurifyStrongSpernerSorter_root_gate]
    exact (C.repairedSorterValue_cycle value i).2
  have hawayComp : ∀ i : Fin N × Fin M,
      C.feedbackGateAddress i ≠ g := by
    intro i hi
    exact hcomp ⟨i, hi⟩
  have hawayRoot : ∀ i : Fin N × Fin M,
      C.feedbackRootSorterGateAddress i ≠ g := by
    intro i hi
    exact hroot ⟨i, hi⟩
  have hfinal : (base.gate g).IsSatisfied value := by
    exact base.replaceGates_base_satisfied_away
      C.feedbackGateAddress (C.feedbackReplacement hM rank)
      value hvalue g hawayComp
  have hsupport : ∀ i v,
      v ∈ (base.gate g).inputs ∪ (base.gate g).outputs →
      C.feedbackCompanion i ≠ v := by
    intro i v hv hsame
    subst v
    exact hprivate g hawayComp hawayRoot i hv
  exact ((base.gate g).isSatisfied_replaceWireValues_away
    value C.feedbackCompanion
    (fun i => repairedCompanion (value (C.feedbackRoot i)))
    hsupport).2 hfinal

end FairDivision.FE.Hardness
