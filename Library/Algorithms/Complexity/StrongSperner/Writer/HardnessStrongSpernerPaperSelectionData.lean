import Algorithms.Complexity.StrongSperner.Feedback.HardnessStrongSpernerFeedbackData
import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerCopyFilterReindex

/-!
# Exact manuscript-indexed selection data of a final FE source solution

A solution of the actual finite source circuit supplies the same root,
copy, label, sorted-value, and good-copy data as the paper's Selection
Lemma. These definitions change only the finite indexing convention:
`q+1` in the gate constructor is identified with `K = 3 N M²`.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Manuscript-indexed unary leaf values. -/
noncomputable def StrongSpernerCircuit.paperSelectionCopies
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (C.labelStageWires (paperPurifyGates N M) +
      (N * paperSorterSteps
        (paperPurifyGates N M + 1)) * 5) → PureValue) :
    Fin (paperCopyCount N M) → Fin N → Fin M → PureValue :=
  fun k i j => C.feedbackCopies value
    ((paperCopyEquiv N M hN hM).symm k) i j

/-- Manuscript-indexed good-copy set. -/
noncomputable def StrongSpernerCircuit.paperSelectionGood
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (C.labelStageWires (paperPurifyGates N M) +
      (N * paperSorterSteps
        (paperPurifyGates N M + 1)) * 5) → PureValue) :
    Finset (Fin (paperCopyCount N M)) :=
  paperGoodCopySet N M hN hM
    (C.feedbackGoodCopies value)

/-- Manuscript-indexed corrected Boolean labels. -/
noncomputable def StrongSpernerCircuit.paperSelectionLabels
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (C.labelStageWires (paperPurifyGates N M) +
      (N * paperSorterSteps
        (paperPurifyGates N M + 1)) * 5) → PureValue) :
    Fin N → Fin (paperCopyCount N M) → PureValue :=
  fun i k => C.feedbackLabels hM value i
    ((paperCopyEquiv N M hN hM).symm k)

/-- Manuscript-indexed sorted values. -/
noncomputable def StrongSpernerCircuit.paperSelectionSorted
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (C.labelStageWires (paperPurifyGates N M) +
      (N * paperSorterSteps
        (paperPurifyGates N M + 1)) * 5) → PureValue) :
    Fin N → Fin (paperCopyCount N M) → PureValue :=
  fun i k => C.feedbackSorted hM value i
    ((paperCopyEquiv N M hN hM).symm k)

/-- The actual good-copy lower bound becomes exactly the bound used
in the manuscript's Selection Lemma. -/
theorem StrongSpernerCircuit.paperSelectionGood_card_ge
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (C.labelStageWires (paperPurifyGates N M) +
      (N * paperSorterSteps
        (paperPurifyGates N M + 1)) * 5) → PureValue)
    (hvalue : (strongSpernerPaperCircuit
      C hN hM).IsSolution value) :
    paperCopyCount N M - N * M ≤
      (C.paperSelectionGood hN hM value).card := by
  have hraw := C.feedbackGoodCopies_card_ge
    hM (paperFeedbackRank N M hN hM) value hvalue
  rw [paperSelectionGood, paperGoodCopySet_card]
  simpa only [paperPurifyGates_add_one N M hN hM] using hraw

/-- On good manuscript-indexed copies, each label is exactly the
promised StrongSperner sign at the unary-decoded point. -/
theorem StrongSpernerCircuit.paperSelectionGood_label
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (C.labelStageWires (paperPurifyGates N M) +
      (N * paperSorterSteps
        (paperPurifyGates N M + 1)) * 5) → PureValue)
    (hvalue : (strongSpernerPaperCircuit
      C hN hM).IsSolution value)
    (k : Fin (paperCopyCount N M))
    (hk : k ∈ C.paperSelectionGood hN hM value)
    (i : Fin N) :
    C.paperSelectionLabels hN hM value i k =
      pureBit ((C.promisedLabel hM).label
        (unaryPoint hM (C.paperSelectionCopies
          hN hM value) k) i) := by
  have hkraw : (paperCopyEquiv N M hN hM).symm k ∈
      C.feedbackGoodCopies value :=
    (mem_paperGoodCopySet_iff N M hN hM
      (C.feedbackGoodCopies value) k).1 hk
  exact C.feedbackGoodCopy_label hM
    (paperFeedbackRank N M hN hM)
    value hvalue _ hkraw i

/-- Pure original roots agree with each reindexed copy's unary
leaf values. -/
theorem StrongSpernerCircuit.paperSelectionCopy_of_pureRoot
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (C.labelStageWires (paperPurifyGates N M) +
      (N * paperSorterSteps
        (paperPurifyGates N M + 1)) * 5) → PureValue)
    (hvalue : (strongSpernerPaperCircuit
      C hN hM).IsSolution value)
    (k : Fin (paperCopyCount N M))
    (i : Fin N) (j : Fin M)
    (hpure : (C.feedbackRoots value i j).IsPure) :
    C.paperSelectionCopies hN hM value k i j =
      C.feedbackRoots value i j := by
  exact C.feedbackCopy_of_pureRoot hM
    (paperFeedbackRank N M hN hM)
    value hvalue _ i j hpure

end FairDivision.FE.Hardness
