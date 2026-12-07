import Algorithms.Complexity.StrongSperner.Feedback.HardnessStrongSpernerFeedbackProducer
import Algorithms.Complexity.PureCircuit.Representation.HardnessPureCircuitFiniteValueReplacement
import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitFeedbackRepair

/-!
# Canonical repair of the old free-root companion values

The final feedback circuit may leave a companion wire garbage when its
selected sorter value is garbage. Existing purification lemmas use the
preliminary free-root cycles. We replace each companion value by the
canonical complement of its original root value; all root and label
wires retain their values.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Distinct unary inputs have distinct old companion wires. -/
theorem StrongSpernerCircuit.feedbackCompanion_injective
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates) :
    Function.Injective (C.feedbackCompanion (q := q)) := by
  intro i j hij
  have hsort := (parallelSorterWireCode
    (C.labelStageWires q) N (q + 1)).injective hij
  have hlabel : feedbackCompanionWire C i =
      feedbackCompanionWire C j := Sum.inl.inj hsort
  unfold feedbackCompanionWire at hlabel
  have hbool := (boolBlockWireCode
    ((12 + (N * M) * 2) + (N * M) * (q * 2))
    ((q + 1) * C.correctedUnaryGates)).injective hlabel
  have hchain := (purifyChainWireCode
    (12 + (N * M) * 2) N M q).injective
      (Sum.inl.inj hbool)
  have hfree := (freeRootWireCode N M).injective
    (Sum.inl.inj hchain)
  exact congrArg Prod.fst (Sum.inr.inj hfree)

/-- A root wire is not any companion wire, including its own. -/
theorem StrongSpernerCircuit.feedbackRoot_ne_companion
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (root companion : Fin N × Fin M) :
    C.feedbackCompanion (q := q) companion ≠
      C.feedbackRoot root := by
  intro h
  have hsort := (parallelSorterWireCode
    (C.labelStageWires q) N (q + 1)).injective h
  have hlabel : feedbackCompanionWire C companion =
      feedbackRootWire C root := Sum.inl.inj hsort
  unfold feedbackCompanionWire feedbackRootWire at hlabel
  have hbool := (boolBlockWireCode
    ((12 + (N * M) * 2) + (N * M) * (q * 2))
    ((q + 1) * C.correctedUnaryGates)).injective hlabel
  have hchain := (purifyChainWireCode
    (12 + (N * M) * 2) N M q).injective
      (Sum.inl.inj hbool)
  have hfree := (freeRootWireCode N M).injective
    (Sum.inl.inj hchain)
  have htag : (companion, true) = (root, false) :=
    Sum.inr.inj hfree
  have hbad : true = false := congrArg Prod.snd htag
  cases hbad

/-- The full preliminary assignment with only old companion wires
repaired. -/
noncomputable def StrongSpernerCircuit.repairedSorterValue
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (value : Fin (C.labelStageWires q +
      (N * paperSorterSteps (q + 1)) * 5) → PureValue) :
    Fin (C.labelStageWires q +
      (N * paperSorterSteps (q + 1)) * 5) → PureValue :=
  replaceWireValues value C.feedbackCompanion
    (fun i => repairedCompanion (value (C.feedbackRoot i)))

/-- Every original root keeps exactly its original final-circuit
value in the repaired assignment. -/
theorem StrongSpernerCircuit.repairedSorterValue_root
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (value : Fin (C.labelStageWires q +
      (N * paperSorterSteps (q + 1)) * 5) → PureValue)
    (i : Fin N × Fin M) :
    C.repairedSorterValue value (C.feedbackRoot i) =
      value (C.feedbackRoot i) := by
  exact replaceWireValues_away value C.feedbackCompanion
    (fun j => repairedCompanion (value (C.feedbackRoot j)))
    (C.feedbackRoot i)
    (fun j => C.feedbackRoot_ne_companion i j)

/-- Every companion receives the canonical complement of its own
root's original value. -/
theorem StrongSpernerCircuit.repairedSorterValue_companion
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (value : Fin (C.labelStageWires q +
      (N * paperSorterSteps (q + 1)) * 5) → PureValue)
    (i : Fin N × Fin M) :
    C.repairedSorterValue value (C.feedbackCompanion i) =
      repairedCompanion (value (C.feedbackRoot i)) := by
  exact replaceWireValues_at value C.feedbackCompanion
    (fun j => repairedCompanion (value (C.feedbackRoot j)))
    C.feedbackCompanion_injective i

/-- A repaired assignment satisfies both old two-NOT cycle gates
for every unary root. -/
theorem StrongSpernerCircuit.repairedSorterValue_cycle
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (value : Fin (C.labelStageWires q +
      (N * paperSorterSteps (q + 1)) * 5) → PureValue)
    (i : Fin N × Fin M) :
    (PureGate.neg (C.feedbackRoot i)
      (C.feedbackCompanion i)).IsSatisfied
        (C.repairedSorterValue value) ∧
    (PureGate.neg (C.feedbackCompanion i)
      (C.feedbackRoot i)).IsSatisfied
        (C.repairedSorterValue value) := by
  apply repairedCompanion_cycle_satisfied value
    (C.feedbackRoot i) (C.feedbackCompanion i)
  · exact (C.feedbackRoot_ne_companion i i).symm
  · exact C.repairedSorterValue_root value i
  · exact C.repairedSorterValue_companion value i

end FairDivision.FE.Hardness
