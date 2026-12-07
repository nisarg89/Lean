import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPaperSelectionData

/-!
# Robust sorter guarantees at manuscript copy indices

The concrete finite sorter already gives a zero prefix and one suffix
on its `q+1` indexed label sequence. The canonical finite equivalence
preserves copy values, filter cardinalities, and numerical ranks, so
these become the exact premises of the manuscript's Selection Lemma.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The paper-indexed sorted values have the exact zero-prefix and
one-suffix behavior of the concrete comparator network. -/
theorem StrongSpernerCircuit.paperSelectionSorted_prefix_suffix
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (C.labelStageWires (paperPurifyGates N M) +
      (N * paperSorterSteps
        (paperPurifyGates N M + 1)) * 5) → PureValue)
    (hvalue : (strongSpernerPaperCircuit
      C hN hM).IsSolution value)
    (i : Fin N) :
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
      C.paperSelectionSorted hN hM value i k = .one) := by
  classical
  let e := paperCopyEquiv N M hN hM
  have hraw := C.feedbackSorted_prefix_suffix hM
    (paperFeedbackRank N M hN hM) value hvalue i
  have hzeroCount :
      (Finset.univ.filter
        (fun k : Fin (paperCopyCount N M) =>
          C.feedbackLabels hM value i (e.symm k) = .zero)).card =
      (Finset.univ.filter
        (fun k : Fin (paperPurifyGates N M + 1) =>
          C.feedbackLabels hM value i k = .zero)).card :=
    card_filter_reindex_fin e (fun k => C.feedbackLabels hM value i k = .zero)
  have honeCount :
      (Finset.univ.filter
        (fun k : Fin (paperCopyCount N M) =>
          C.feedbackLabels hM value i (e.symm k) = .one)).card =
      (Finset.univ.filter
        (fun k : Fin (paperPurifyGates N M + 1) =>
          C.feedbackLabels hM value i k = .one)).card :=
    card_filter_reindex_fin e (fun k => C.feedbackLabels hM value i k = .one)
  constructor
  · intro k hk
    have hkraw : (e.symm k).val <
        (Finset.univ.filter
          (fun copy : Fin (paperPurifyGates N M + 1) =>
            C.feedbackLabels hM value i copy = .zero)).card := by
      change k.val <
        (Finset.univ.filter
          (fun copy : Fin (paperCopyCount N M) =>
            C.feedbackLabels hM value i (e.symm copy) = .zero)).card at hk
      rw [hzeroCount] at hk
      simpa [e, paperCopyEquiv_symm_val] using hk
    exact hraw.1 (e.symm k) hkraw
  · intro k hk
    have hkraw :
        (paperPurifyGates N M + 1) -
          (Finset.univ.filter
            (fun copy : Fin (paperPurifyGates N M + 1) =>
              C.feedbackLabels hM value i copy = .one)).card ≤
          (e.symm k).val := by
      change paperCopyCount N M -
        (Finset.univ.filter
          (fun copy : Fin (paperCopyCount N M) =>
            C.feedbackLabels hM value i (e.symm copy) = .one)).card ≤ k.val at hk
      rw [honeCount] at hk
      simpa [e, paperCopyEquiv_symm_val,
        paperPurifyGates_add_one N M hN hM] using hk
    exact hraw.2 (e.symm k) hkraw

end FairDivision.FE.Hardness
