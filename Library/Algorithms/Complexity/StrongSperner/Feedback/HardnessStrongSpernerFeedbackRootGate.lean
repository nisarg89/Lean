import Algorithms.Complexity.StrongSperner.Feedback.HardnessStrongSpernerFeedbackCircuit

/-!
# The retained root-producing gates in the FE feedback array

Only companion-producing gates are replaced. These address lemmas
separate them from the root-producing gates and remove the auxiliary
root-gate premise from the pure-feedback theorem.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Root-producing NOT gate address in the enlarged sorter array. -/
def StrongSpernerCircuit.feedbackRootSorterGateAddress
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (i : Fin N × Fin M) :
    Fin (C.labelStageGates q +
      (N * paperSorterSteps (q + 1)) * 5) :=
  parallelSorterGateCode (C.labelStageGates q) N (q + 1)
    (.inl (feedbackRootGateAddress C i))

/-- A companion-producing address never equals a root-producing
address, even for the same unary input. -/
theorem StrongSpernerCircuit.feedbackGate_ne_rootGate
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (i j : Fin N × Fin M) :
    C.feedbackGateAddress (q := q) i ≠
      C.feedbackRootSorterGateAddress j := by
  intro h
  have hraw := (parallelSorterGateCode
    (C.labelStageGates q) N (q + 1)).injective h
  have hlabel : feedbackCompanionGateAddress C i =
      feedbackRootGateAddress C j := Sum.inl.inj hraw
  unfold feedbackCompanionGateAddress feedbackRootGateAddress at hlabel
  have hbool := (boolBlockGateCode
    ((11 + (N * M) * 2) + (N * M) * q)
    ((q + 1) * C.correctedUnaryGates)).injective hlabel
  have hchain := (purifyChainGateCode
    (11 + (N * M) * 2) N M q).injective (Sum.inl.inj hbool)
  have hbase := (freeRootGateCode N M).injective
    (Sum.inl.inj hchain)
  have htag : (i, true) = (j, false) := Sum.inr.inj hbase
  have hbad : true = false := congrArg Prod.snd htag
  cases hbad

/-- The preliminary sorter array retains the old second NOT gate. -/
theorem freePurifyStrongSpernerSorter_root_gate
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (i : Fin N × Fin M) :
    (freePurifyStrongSpernerSorterCircuit C hM q).gate
      (C.feedbackRootSorterGateAddress i) =
      .neg (C.feedbackCompanion i) (C.feedbackRoot i) := by
  have gate := parallelSorterRawCircuit_base_gate (C.labelStageWires_pos q)
    (freePurifyStrongSpernerCircuit C hM q) (C.labelStageOutputWireAt hM)
    (feedbackRootGateAddress C i)
  rw [freePurifyStrongSperner_root_gate] at gate
  exact gate

/-- The final feedback circuit retains the root-producing second NOT
gate at its exact address. -/
theorem strongSpernerFeedbackCircuit_root_gate
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (rank : Fin N × Fin M → Fin (q + 1))
    (i : Fin N × Fin M) :
    (strongSpernerFeedbackCircuit C hM rank).gate
      (C.feedbackRootSorterGateAddress i) =
      .neg (C.feedbackCompanion i) (C.feedbackRoot i) := by
  rw [strongSpernerFeedbackCircuit,
    (freePurifyStrongSpernerSorterCircuit C hM q).replaceGates_away C.feedbackGateAddress
        (C.feedbackReplacement hM rank)
        (C.feedbackRootSorterGateAddress i)]
  · exact freePurifyStrongSpernerSorter_root_gate C hM i
  · intro j
    exact C.feedbackGate_ne_rootGate j i

/-- In every final solution, a pure selected sorted value is equal
to the original unary root. -/
theorem strongSpernerFeedbackCircuit_selected_pure_root
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (rank : Fin N × Fin M → Fin (q + 1))
    (value : Fin (C.labelStageWires q +
      (N * paperSorterSteps (q + 1)) * 5) → PureValue)
    (hvalue : (strongSpernerFeedbackCircuit
      C hM rank).IsSolution value)
    (i : Fin N × Fin M)
    (hpure : (value (C.sortedLabelWire hM i.1
      (rank i))).IsPure) :
    value (C.feedbackRoot i) =
      value (C.sortedLabelWire hM i.1 (rank i)) := by
  apply strongSpernerFeedbackCircuit_root_eq_selected_of_pure
    C hM rank value hvalue
  · intro j
    rw [← strongSpernerFeedbackCircuit_root_gate C hM rank j]
    exact hvalue (C.feedbackRootSorterGateAddress j)
  · exact hpure

end FairDivision.FE.Hardness
