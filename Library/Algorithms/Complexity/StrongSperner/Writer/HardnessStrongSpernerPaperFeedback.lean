import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPaperSorted

/-!
# Pure selected-rank feedback at manuscript indices

Each selected rank in the final concrete circuit is the manuscript's
rank after copy reindexing. When its sorter output is pure, the two
actual NOT gates force the corresponding original unary root to that
same value. This is exactly the conditional feedback premise used by
the Section 4 Selection Lemma.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The original unary root equals a pure selected sorter value at
the manuscript's sampled rank. -/
theorem StrongSpernerCircuit.paperSelection_root_eq_selected_of_pure
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (C.labelStageWires (paperPurifyGates N M) +
      (N * paperSorterSteps
        (paperPurifyGates N M + 1)) * 5) → PureValue)
    (hvalue : (strongSpernerPaperCircuit
      C hN hM).IsSolution value)
    (i : Fin N) (j : Fin M)
    (hpure : (C.paperSelectionSorted hN hM value i
      (paperSelectedRank N M hN hM j)).IsPure) :
    C.feedbackRoots value i j =
      C.paperSelectionSorted hN hM value i
        (paperSelectedRank N M hN hM j) := by
  let e := paperCopyEquiv N M hN hM
  let selected := paperSelectedRank N M hN hM j
  let raw := paperFeedbackRank N M hN hM (i, j)
  have hrank : e.symm selected = raw := by
    calc
      e.symm selected = e.symm (e raw) :=
        congrArg e.symm (paperFeedbackRank_reindexed N M hN hM (i, j)).symm
      _ = raw := e.symm_apply_apply raw
  have hsorted :
      C.paperSelectionSorted hN hM value i selected =
        value (C.sortedLabelWire hM i raw) := by
    change C.repairedSorterValue value
        (C.sortedLabelWire hM i (e.symm selected)) =
      value (C.sortedLabelWire hM i raw)
    rw [hrank]
    exact C.repairedSorterValue_sorted hM value i raw
  have hpureRaw :
      (value (C.sortedLabelWire hM i raw)).IsPure := by
    rw [← hsorted]
    exact hpure
  have hfinal :=
    strongSpernerFeedbackCircuit_selected_pure_root
      C hM (paperFeedbackRank N M hN hM)
      value hvalue (i, j) hpureRaw
  calc
    C.feedbackRoots value i j =
        value (C.feedbackRoot (i, j)) :=
      C.feedbackRoots_eq_final value i j
    _ = value (C.sortedLabelWire hM i raw) := hfinal
    _ = C.paperSelectionSorted hN hM value i selected :=
      hsorted.symm

end FairDivision.FE.Hardness
