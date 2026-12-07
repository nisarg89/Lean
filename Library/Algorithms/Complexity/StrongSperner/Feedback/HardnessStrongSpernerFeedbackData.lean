import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerCopyReindex
import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitSelectionConditionalFeedback

/-!
# Semantic data extracted from one final feedback assignment

A final satisfying assignment is first repaired at the unused old
companion wires. The preliminary sorter and label lemmas then supply
a purification value, numbered unary copies, a good-copy set, exact
corrected labels, and robust sorted values. These are named here so
the paper's Selection Lemma can be applied without hiding any wire
interpretation.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Repaired values on the preliminary label-stage wires. -/
noncomputable def StrongSpernerCircuit.feedbackLabelValue
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (value : Fin (C.labelStageWires q +
      (N * paperSorterSteps (q + 1)) * 5) → PureValue) :
    Fin (C.labelStageWires q) → PureValue :=
  C.sorterBaseValue (C.repairedSorterValue value)

/-- Repaired values on the free-root and PURIFY prefix wires. -/
noncomputable def StrongSpernerCircuit.feedbackPurifyValue
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (value : Fin (C.labelStageWires q +
      (N * paperSorterSteps (q + 1)) * 5) → PureValue) :
    Fin ((12 + (N * M) * 2) + (N * M) * (q * 2)) →
      PureValue :=
  freePurifyStrongSpernerBaseValue C
    (C.feedbackLabelValue value)

/-- The original unary-root values read from the repaired prefix. -/
noncomputable def StrongSpernerCircuit.feedbackRoots
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (value : Fin (C.labelStageWires q +
      (N * paperSorterSteps (q + 1)) * 5) → PureValue) :
    Fin N → Fin M → PureValue :=
  fun i j => C.feedbackPurifyValue value
    (purifyChainWireCode (12 + (N * M) * 2) N M q
      (.inl (freeUnaryRoot (i, j))))

/-- The numbered unary leaves used by the manuscript's selection
argument. -/
noncomputable def StrongSpernerCircuit.feedbackCopies
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (value : Fin (C.labelStageWires q +
      (N * paperSorterSteps (q + 1)) * 5) → PureValue) :
    Fin (q + 1) → Fin N → Fin M → PureValue :=
  fun copy i j =>
    purifyChainFamilyCopies
      (purifyChainStageWire freeUnaryRoot)
      purifyChainLeafWire
      (C.feedbackPurifyValue value)
      (i, j) copy

/-- Good copies are precisely those with pure values on every
numbered unary leaf. -/
noncomputable def StrongSpernerCircuit.feedbackGoodCopies
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (value : Fin (C.labelStageWires q +
      (N * paperSorterSteps (q + 1)) * 5) → PureValue) :
    Finset (Fin (q + 1)) :=
  goodPurificationCopies (q + 1)
    (fun (i : Fin N × Fin M) copy => C.feedbackCopies value copy i.1 i.2)

/-- Corrected label values from the repaired preliminary array. -/
noncomputable def StrongSpernerCircuit.feedbackLabels
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (value : Fin (C.labelStageWires q +
      (N * paperSorterSteps (q + 1)) * 5) → PureValue) :
    Fin N → Fin (q + 1) → PureValue :=
  fun i copy => C.feedbackLabelValue value
    (C.labelStageOutputWireAt hM i copy)

/-- Sorted values from the repaired preliminary array. -/
noncomputable def StrongSpernerCircuit.feedbackSorted
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (value : Fin (C.labelStageWires q +
      (N * paperSorterSteps (q + 1)) * 5) → PureValue) :
    Fin N → Fin (q + 1) → PureValue :=
  fun i rank => C.repairedSorterValue value
    (C.sortedLabelWire hM i rank)

/-- The repaired label-stage values satisfy the actual free-root,
PURIFY, and corrected Boolean gate array. -/
theorem StrongSpernerCircuit.feedbackLabelValue_solution
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (rank : Fin N × Fin M → Fin (q + 1))
    (value : Fin (C.labelStageWires q +
      (N * paperSorterSteps (q + 1)) * 5) → PureValue)
    (hvalue : (strongSpernerFeedbackCircuit
      C hM rank).IsSolution value) :
    (freePurifyStrongSpernerCircuit C hM q).IsSolution (C.feedbackLabelValue value) := by
  exact freePurifyStrongSpernerSorter_base_solution
    C hM (C.repairedSorterValue value)
    (strongSpernerFeedbackCircuit_repaired_base_solution
      C hM rank value hvalue)

/-- The repaired free-root/PURIFY prefix is a solution of its actual
finite gate array. -/
theorem StrongSpernerCircuit.feedbackPurifyValue_solution
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (rank : Fin N × Fin M → Fin (q + 1))
    (value : Fin (C.labelStageWires q +
      (N * paperSorterSteps (q + 1)) * 5) → PureValue)
    (hvalue : (strongSpernerFeedbackCircuit
      C hM rank).IsSolution value) :
    (freePurifyCircuit N M q).IsSolution (C.feedbackPurifyValue value) := by
  exact (freePurifyParallelBoolCircuit_goodCopies
    (C.unaryCorrectedLabelCircuit hM)
    (C.feedbackLabelValue value)
    (C.feedbackLabelValue_solution hM rank value hvalue)).1

/-- The repaired original unary-root value equals the value of the
same root wire in the final feedback solution. -/
theorem StrongSpernerCircuit.feedbackRoots_eq_final
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (value : Fin (C.labelStageWires q +
      (N * paperSorterSteps (q + 1)) * 5) → PureValue)
    (i : Fin N) (j : Fin M) :
    C.feedbackRoots value i j =
      value (C.feedbackRoot (i, j)) := by
  change C.repairedSorterValue value
      (C.feedbackRoot (i, j)) =
    value (C.feedbackRoot (i, j))
  exact C.repairedSorterValue_root value (i, j)

/-- At least `K-NM` numbered leaves are good in every final
feedback solution. -/
theorem StrongSpernerCircuit.feedbackGoodCopies_card_ge
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (rank : Fin N × Fin M → Fin (q + 1))
    (value : Fin (C.labelStageWires q +
      (N * paperSorterSteps (q + 1)) * 5) → PureValue)
    (hvalue : (strongSpernerFeedbackCircuit
      C hM rank).IsSolution value) :
    (q + 1) - N * M ≤
      (C.feedbackGoodCopies value).card := by
  exact freePurifyStrongSperner_goodCopies_card_ge
    C hM (C.feedbackLabelValue value)
    (C.feedbackLabelValue_solution hM rank value hvalue)

/-- A pure original root is copied into every selected leaf, in
particular every good copy. -/
theorem StrongSpernerCircuit.feedbackCopy_of_pureRoot
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (rank : Fin N × Fin M → Fin (q + 1))
    (value : Fin (C.labelStageWires q +
      (N * paperSorterSteps (q + 1)) * 5) → PureValue)
    (hvalue : (strongSpernerFeedbackCircuit
      C hM rank).IsSolution value)
    (copy : Fin (q + 1))
    (i : Fin N) (j : Fin M)
    (hpure : (C.feedbackRoots value i j).IsPure) :
    C.feedbackCopies value copy i j =
      C.feedbackRoots value i j := by
  exact freePurifyCircuit_copy_of_pureRoot
    N M q (C.feedbackPurifyValue value)
    (C.feedbackPurifyValue_solution hM rank value hvalue)
    (i, j) (C.feedbackRoots value i j) hpure rfl copy

/-- On each good copy, every corrected label wire equals the
promised StrongSperner bit at that copy's unary grid point. -/
theorem StrongSpernerCircuit.feedbackGoodCopy_label
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (rank : Fin N × Fin M → Fin (q + 1))
    (value : Fin (C.labelStageWires q +
      (N * paperSorterSteps (q + 1)) * 5) → PureValue)
    (hvalue : (strongSpernerFeedbackCircuit
      C hM rank).IsSolution value)
    (copy : Fin (q + 1))
    (hgood : copy ∈ C.feedbackGoodCopies value)
    (i : Fin N) :
    C.feedbackLabels hM value i copy =
      pureBit ((C.promisedLabel hM).label
        (unaryPoint hM (C.feedbackCopies value) copy) i) := by
  exact freePurifyStrongSperner_goodCopy_label
    C hM (C.feedbackLabelValue value)
    (C.feedbackLabelValue_solution hM rank value hvalue)
    copy hgood i

/-- For every coordinate, the repaired label values and sorted values
satisfy the paper's exact robust zero-prefix and one-suffix facts. -/
theorem StrongSpernerCircuit.feedbackSorted_prefix_suffix
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (rank : Fin N × Fin M → Fin (q + 1))
    (value : Fin (C.labelStageWires q +
      (N * paperSorterSteps (q + 1)) * 5) → PureValue)
    (hvalue : (strongSpernerFeedbackCircuit
      C hM rank).IsSolution value)
    (i : Fin N) :
    (∀ k : Fin (q + 1),
      k.val < (Finset.univ.filter
        (fun copy : Fin (q + 1) =>
          C.feedbackLabels hM value i copy = .zero)).card →
      C.feedbackSorted hM value i k = .zero) ∧
    (∀ k : Fin (q + 1),
      (q + 1) - (Finset.univ.filter
        (fun copy : Fin (q + 1) =>
          C.feedbackLabels hM value i copy = .one)).card ≤ k.val →
      C.feedbackSorted hM value i k = .one) := by
  exact freePurifyStrongSpernerSorter_sorted
    C hM (C.repairedSorterValue value)
    (strongSpernerFeedbackCircuit_repaired_base_solution
      C hM rank value hvalue) i

end FairDivision.FE.Hardness
