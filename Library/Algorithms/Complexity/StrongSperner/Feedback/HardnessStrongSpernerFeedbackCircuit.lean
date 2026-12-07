import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterAssembly
import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitFeedbackAddresses
import Algorithms.Complexity.PureCircuit.Representation.HardnessPureCircuitFiniteGateReplacement

/-!
# The concrete selected-rank feedback circuit

The preliminary label and sorter array has a free two-NOT cycle for
all original unary inputs. This finite circuit replaces the first NOT
of each cycle by a NOT of the selected sorted wire. The second NOT
still produces the root. Thus a pure selected value is copied to the
root, exactly as needed by the conditional Selection Lemma. The gate
replacement keeps every output address unchanged.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The exact sorter-stage gate address of the old companion-producing
NOT constraint for unary input `i`. -/
def StrongSpernerCircuit.feedbackGateAddress
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (i : Fin N × Fin M) :
    Fin (C.labelStageGates q +
      (N * paperSorterSteps (q + 1)) * 5) :=
  parallelSorterGateCode (C.labelStageGates q) N (q + 1)
    (.inl (feedbackCompanionGateAddress C i))

/-- The root and companion in the final sorter-stage wire space. -/
def StrongSpernerCircuit.feedbackRoot
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (i : Fin N × Fin M) :
    Fin (C.labelStageWires q +
      (N * paperSorterSteps (q + 1)) * 5) :=
  parallelSorterOldWire (feedbackRootWire C i)

def StrongSpernerCircuit.feedbackCompanion
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (i : Fin N × Fin M) :
    Fin (C.labelStageWires q +
      (N * paperSorterSteps (q + 1)) * 5) :=
  parallelSorterOldWire (feedbackCompanionWire C i)

/-- A rank choice is kept explicit so that the finite construction
works independently of the paper's numerical choice of `K`. -/
def StrongSpernerCircuit.feedbackReplacement
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (rank : Fin N × Fin M → Fin (q + 1))
    (i : Fin N × Fin M) :
    PureGate (C.labelStageWires q +
      (N * paperSorterSteps (q + 1)) * 5) :=
  .neg (C.sortedLabelWire hM i.1 (rank i))
    (C.feedbackCompanion i)

/-- The actual raw simultaneous-constraint circuit, including the
changed feedback connections. -/
noncomputable def strongSpernerFeedbackCircuit
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (rank : Fin N × Fin M → Fin (q + 1)) :
    PureCircuit
      (C.labelStageWires q +
        (N * paperSorterSteps (q + 1)) * 5)
      (C.labelStageGates q +
        (N * paperSorterSteps (q + 1)) * 5) :=
  (freePurifyStrongSpernerSorterCircuit C hM q).replaceGates
    C.feedbackGateAddress
    (C.feedbackReplacement hM rank)

/-- Different unary inputs designate different companion-producing
gate addresses. -/
theorem StrongSpernerCircuit.feedbackGateAddress_injective
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates) :
    Function.Injective (C.feedbackGateAddress (q := q)) := by
  intro i j hij
  unfold StrongSpernerCircuit.feedbackGateAddress at hij
  have hraw : feedbackCompanionGateAddress (q := q) C i =
      feedbackCompanionGateAddress (q := q) C j := by
    have h := (parallelSorterGateCode
      (C.labelStageGates q) N (q + 1)).injective hij
    exact Sum.inl.inj h
  unfold feedbackCompanionGateAddress at hraw
  have hbool := (boolBlockGateCode
    ((11 + (N * M) * 2) + (N * M) * q)
    ((q + 1) * C.correctedUnaryGates)).injective hraw
  have hchain :
      purifyChainGateCode (11 + (N * M) * 2) N M q
        (.inl (freeRootGateCode N M (.inr (i, true)))) =
      purifyChainGateCode (11 + (N * M) * 2) N M q
        (.inl (freeRootGateCode N M (.inr (j, true)))) :=
    Sum.inl.inj hbool
  have hbase := (purifyChainGateCode
    (11 + (N * M) * 2) N M q).injective hchain
  have hfree : freeRootGateCode N M (.inr (i, true)) =
      freeRootGateCode N M (.inr (j, true)) :=
    Sum.inl.inj hbase
  have htag := (freeRootGateCode N M).injective hfree
  exact congrArg Prod.fst (Sum.inr.inj htag)

/-- The old companion-producing gate at its nested sorter address. -/
theorem freePurifyStrongSpernerSorter_companion_gate
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (i : Fin N × Fin M) :
    (freePurifyStrongSpernerSorterCircuit C hM q).gate
      (C.feedbackGateAddress i) =
      .neg (C.feedbackRoot i) (C.feedbackCompanion i) := by
  have e := parallelSorterRawCircuit_base_gate (C.labelStageWires_pos q)
    (freePurifyStrongSpernerCircuit C hM q) (C.labelStageOutputWireAt hM)
    (feedbackCompanionGateAddress C i)
  rw [freePurifyStrongSperner_companion_gate] at e
  exact e

/-- The changed NOT gate is exactly the selected sorter-to-companion
connection. -/
theorem strongSpernerFeedbackCircuit_companion_gate
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (rank : Fin N × Fin M → Fin (q + 1))
    (i : Fin N × Fin M) :
    (strongSpernerFeedbackCircuit C hM rank).gate
      (C.feedbackGateAddress i) =
      .neg (C.sortedLabelWire hM i.1 (rank i))
        (C.feedbackCompanion i) := by
  exact (freePurifyStrongSpernerSorterCircuit C hM q).replaceGates_at C.feedbackGateAddress
      (C.feedbackReplacement hM rank)
      C.feedbackGateAddress_injective i

/-- Every changed gate has exactly the same output wire as the old
companion-producing NOT gate. -/
theorem strongSpernerFeedbackCircuit_outputs_unchanged
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (rank : Fin N × Fin M → Fin (q + 1))
    (g : Fin (C.labelStageGates q +
      (N * paperSorterSteps (q + 1)) * 5)) :
    ((strongSpernerFeedbackCircuit C hM rank).gate g).outputs =
      ((freePurifyStrongSpernerSorterCircuit C hM q).gate g).outputs := by
  apply (freePurifyStrongSpernerSorterCircuit C hM q).replaceGates_outputs_eq C.feedbackGateAddress
      (C.feedbackReplacement hM rank)
      C.feedbackGateAddress_injective
  intro i
  rw [freePurifyStrongSpernerSorter_companion_gate C hM i]
  rfl

/-- A pure selected sorter output forces the corresponding original
unary root to the same Boolean value. -/
theorem strongSpernerFeedbackCircuit_root_eq_selected_of_pure
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (rank : Fin N × Fin M → Fin (q + 1))
    (value : Fin (C.labelStageWires q +
      (N * paperSorterSteps (q + 1)) * 5) → PureValue)
    (hvalue : (strongSpernerFeedbackCircuit
      C hM rank).IsSolution value)
    (hrootGate : ∀ i : Fin N × Fin M,
      (PureGate.neg (C.feedbackCompanion i)
        (C.feedbackRoot i)).IsSatisfied value)
    (i : Fin N × Fin M)
    (hpure : (value (C.sortedLabelWire hM i.1
      (rank i))).IsPure) :
    value (C.feedbackRoot i) =
      value (C.sortedLabelWire hM i.1 (rank i)) := by
  have hfirst : (PureGate.neg
      (C.sortedLabelWire hM i.1 (rank i))
      (C.feedbackCompanion i)).IsSatisfied value := by
    rw [← strongSpernerFeedbackCircuit_companion_gate
      C hM rank i]
    exact hvalue (C.feedbackGateAddress i)
  exact feedbackRoot_eq_sorted_of_pure value
    (C.sortedLabelWire hM i.1 (rank i))
    (C.feedbackCompanion i) (C.feedbackRoot i)
    hpure hfirst (hrootGate i)

end FairDivision.FE.Hardness
