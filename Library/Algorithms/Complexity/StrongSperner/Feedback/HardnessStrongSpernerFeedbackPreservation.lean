import Algorithms.Complexity.StrongSperner.Feedback.HardnessStrongSpernerFeedbackSemanticBridge
import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitSelectionWindow
import Mathlib.Tactic

/-!
# Values preserved by the feedback repair and the paper copy count

The repair touches only old companion wires. All selected labels and
all final sorter wires remain unchanged. The manuscript uses exactly
`K = 3 N M²` purified copies, realized by `q = K-1` chain gates per
unary input.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Repairing old companions leaves every sorted output unchanged. -/
theorem StrongSpernerCircuit.repairedSorterValue_sorted
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (value : Fin (C.labelStageWires q +
      (N * paperSorterSteps (q + 1)) * 5) → PureValue)
    (coordinate : Fin N) (rank : Fin (q + 1)) :
    C.repairedSorterValue value
      (C.sortedLabelWire hM coordinate rank) =
    value (C.sortedLabelWire hM coordinate rank) := by
  exact replaceWireValues_away value C.feedbackCompanion
    (fun i => repairedCompanion (value (C.feedbackRoot i)))
    (C.sortedLabelWire hM coordinate rank)
    (fun i => (C.sortedLabelWire_ne_companion
      hM coordinate rank i).symm)

/-- Repairing old companions leaves every Boolean label output wire
unchanged. -/
theorem StrongSpernerCircuit.repairedSorterValue_label
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (value : Fin (C.labelStageWires q +
      (N * paperSorterSteps (q + 1)) * 5) → PureValue)
    (coordinate : Fin N) (copy : Fin (q + 1)) :
    C.repairedSorterValue value
      (parallelSorterOldWire
        (C.labelStageOutputWireAt hM coordinate copy)) =
    value (parallelSorterOldWire
      (C.labelStageOutputWireAt hM coordinate copy)) := by
  exact replaceWireValues_away value C.feedbackCompanion
    (fun i => repairedCompanion (value (C.feedbackRoot i)))
    (parallelSorterOldWire
      (C.labelStageOutputWireAt hM coordinate copy))
    (by
      intro i h
      have htag := (parallelSorterWireCode
        (C.labelStageWires q) N (q + 1)).injective h
      exact (C.labelOutput_ne_companion
        hM coordinate copy i) (Sum.inl.inj htag).symm)

/-- The manuscript's number of parallel copies. -/
def paperCopyCount (N M : ℕ) : ℕ :=
  3 * N * M * M

/-- The number of PURIFY gates per unary input is one less than the
number of numbered copies. -/
def paperPurifyGates (N M : ℕ) : ℕ :=
  paperCopyCount N M - 1

/-- The paper copy count is positive under its dimension hypotheses. -/
theorem paperCopyCount_pos
    (N M : ℕ) (hN : 0 < N) (hM : 2 ≤ M) :
    0 < paperCopyCount N M := by
  have hMp : 0 < M := by omega
  unfold paperCopyCount
  apply Nat.mul_pos
  · apply Nat.mul_pos
    · apply Nat.mul_pos
      · omega
      · exact hN
    · exact hMp
  · exact hMp

/-- The chosen number of chain gates yields exactly the paper's `K`
copies, including the initial root copy. -/
theorem paperPurifyGates_add_one
    (N M : ℕ) (hN : 0 < N) (hM : 2 ≤ M) :
    paperPurifyGates N M + 1 = paperCopyCount N M := by
  unfold paperPurifyGates
  have hpos := paperCopyCount_pos N M hN hM
  omega

/-- The manuscript rank choice transported to the finite
`q+1` index of the actual PURIFY-chain constructor. -/
def paperFeedbackRank
    (N M : ℕ) (hN : 0 < N) (hM : 2 ≤ M) :
    Fin N × Fin M → Fin (paperPurifyGates N M + 1) :=
  fun i =>
    (paperSelectedRank N M hN hM i.2).cast
      (paperPurifyGates_add_one N M hN hM).symm

/-- The actual finite FE hardness source with the paper's number of
copies and its selected-rank feedback gates. -/
noncomputable def strongSpernerPaperCircuit
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) :=
  strongSpernerFeedbackCircuit C hM
    (paperFeedbackRank N M hN hM)

/-- The paper-specific source retains the one-producer promise. -/
theorem strongSpernerPaperCircuit_producerWellFormed
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) :
    (strongSpernerPaperCircuit C hN hM).ProducerWellFormed :=
  strongSpernerFeedbackCircuit_producerWellFormed
    C hM (paperFeedbackRank N M hN hM)

end FairDivision.FE.Hardness
