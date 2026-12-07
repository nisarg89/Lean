import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPaperFeedback
import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitSelectionConditionalFeedback
import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerWitnessExtraction

/-!
# The manuscript Selection/Solution Lemma for the final FE source

The concrete free-root, PURIFY, corrected Boolean, sorter, and feedback
gate array now supplies all premises of the manuscript's selection
argument. Every satisfying assignment yields a large good-copy set;
its points form a unit cluster, and each coordinate's labels attain
both signs. Sorting the good indices produces a finite witness of the
promised StrongSperner answer relation.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Every satisfying assignment of the actual paper circuit yields
the good-copy cluster and both-sign coverage required by
StrongSperner. -/
theorem strongSpernerPaperCircuit_goodCopiesSolve
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (C.labelStageWires (paperPurifyGates N M) +
      (N * paperSorterSteps
        (paperPurifyGates N M + 1)) * 5) → PureValue)
    (hvalue : (strongSpernerPaperCircuit
      C hN hM).IsSolution value) :
    (C.promisedLabel hM).GoodCopiesSolve
      (unaryPoint hM (C.paperSelectionCopies hN hM value))
      (C.paperSelectionGood hN hM value) := by
  have hgoodCard := C.paperSelectionGood_card_ge
    hN hM value hvalue
  have hsorted : ∀ i : Fin N,
      (∀ k : Fin (paperCopyCount N M),
        k.val < (Finset.univ.filter
          (fun copy : Fin (paperCopyCount N M) =>
            C.paperSelectionLabels hN hM value i copy = .zero)).card →
        C.paperSelectionSorted hN hM value i k = .zero) ∧
      (∀ k : Fin (paperCopyCount N M),
        paperCopyCount N M -
          (Finset.univ.filter
            (fun copy : Fin (paperCopyCount N M) =>
              C.paperSelectionLabels hN hM value i copy = .one)).card ≤ k.val →
        C.paperSelectionSorted hN hM value i k = .one) :=
    C.paperSelectionSorted_prefix_suffix hN hM value hvalue
  apply paperSelection_goodCopiesSolve_conditionalFeedback
    N M hN hM (C.promisedLabel hM)
    (C.feedbackRoots value)
    (C.paperSelectionCopies hN hM value)
    (C.paperSelectionLabels hN hM value)
    (C.paperSelectionSorted hN hM value)
    (C.paperSelectionGood hN hM value)
  · exact hgoodCard
  · intro i j hpure
    exact C.paperSelection_root_eq_selected_of_pure
      hN hM value hvalue i j hpure
  · intro k hk i j hpure
    exact C.paperSelectionCopy_of_pureRoot
      hN hM value hvalue k i j hpure
  · intro k hk i
    have hlabel := C.paperSelectionGood_label
      hN hM value hvalue k hk i
    have bitEncoding (b : Bool) : pureBit b = (if b then .one else .zero) := by
      cases b <;> rfl
    exact hlabel.trans (bitEncoding _)
  · intro i k hk
    exact (hsorted i).1 k hk
  · intro i k hk
    exact (hsorted i).2 k hk

/-- The deterministic good-copy witness extracted from any final
source solution satisfies the key promised StrongSperner relation. -/
theorem strongSpernerPaperCircuit_extract_solution
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (C.labelStageWires (paperPurifyGates N M) +
      (N * paperSorterSteps
        (paperPurifyGates N M + 1)) * 5) → PureValue)
    (hvalue : (strongSpernerPaperCircuit
      C hN hM).IsSolution value) :
    (C.promisedLabel hM).IsSolution
      (enumeratedGoodPoints
        (unaryPoint hM (C.paperSelectionCopies
          hN hM value))
        (C.paperSelectionGood hN hM value)) := by
  exact (C.promisedLabel hM).solution_of_goodCopiesSolve
    (unaryPoint hM (C.paperSelectionCopies hN hM value))
    (C.paperSelectionGood hN hM value)
    (strongSpernerPaperCircuit_goodCopiesSolve
      C hN hM value hvalue)

end FairDivision.FE.Hardness
