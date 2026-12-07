import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerComputableFeedback
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRestrictedPaperSource
import Algorithms.Complexity.PureCircuit.Representation.HardnessPureCircuitWordTransform

/-!
# Executable restricted source for the paper hardness reduction

The finite-search feedback circuit is sent through the same constructive
fanout compiler as the semantic paper circuit. Extensional equality
transports all one-producer and solution-extraction results, while the
source word below is a concrete Boolean list suitable for serialization.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- An executable restricted Pure-Circuit source: finite-search
feedback followed by the constructive fanout compiler. -/
def strongSpernerRestrictedPaperCircuitFin
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) :=
  (strongSpernerPaperCircuitFin C hN hM).closedCircuit

/-- The executable restricted source is extensionally the source
used by the manuscript selection proof. -/
theorem strongSpernerRestrictedPaperCircuitFin_eq
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) :
    (⟨_, _, strongSpernerRestrictedPaperCircuitFin C hN hM⟩ : PackedPureCircuit) =
      ⟨_, _, strongSpernerRestrictedPaperCircuit C hN hM⟩ :=
  congrArg (fun raw => (⟨_, _, raw.closedCircuit⟩ : PackedPureCircuit))
    (strongSpernerPaperCircuitFin_eq C hN hM)

/-- Closing the equal raw circuits produces the same number of wires. -/
theorem strongSpernerRestrictedPaperWireCount_eq
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) :
    (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount =
      (strongSpernerPaperCircuit C hN hM).fanoutClosedWireCount :=
  congrArg (fun raw => raw.fanoutClosedWireCount)
    (strongSpernerPaperCircuitFin_eq C hN hM)

private theorem closedCircuit_solution_cast {wires gates : ℕ}
    (A B : PureCircuit wires gates) (h : A = B)
    (value : Fin A.fanoutClosedWireCount → PureValue) :
    A.closedCircuit.IsSolution value ↔
      B.closedCircuit.IsSolution
        (fun i => value (i.cast (congrArg (fun raw => raw.fanoutClosedWireCount) h).symm)) := by
  subst B
  simp

/-- The same satisfying values are accepted under the two wire index types. -/
theorem strongSpernerRestrictedPaperCircuitFin_solution_iff
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount → PureValue) :
    (strongSpernerRestrictedPaperCircuitFin C hN hM).IsSolution value ↔
      (strongSpernerRestrictedPaperCircuit C hN hM).IsSolution
        (fun i => value (i.cast (strongSpernerRestrictedPaperWireCount_eq C hN hM).symm)) :=
  closedCircuit_solution_cast _ _ (strongSpernerPaperCircuitFin_eq C hN hM) value

/-- The concrete restricted source meets the one-producer and
one-consumer promise. -/
theorem strongSpernerRestrictedPaperCircuitFin_wellFormed
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) :
    (strongSpernerRestrictedPaperCircuitFin C hN hM).WellFormed :=
  (strongSpernerPaperCircuitFin C hN hM).closedCircuit_wellFormed
    (strongSpernerPaperCircuitFin_producerWellFormed C hN hM)

/-- The exact Boolean input word of the restricted source reduction. -/
def strongSpernerRestrictedPaperSourceBits
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) : List Bool :=
  pureCircuitBits
    (strongSpernerRestrictedPaperCircuitFin C hN hM)

set_option maxHeartbeats 1200000 in
/-- The executable frame serializes the same circuit as the semantic source. -/
theorem strongSpernerRestrictedPaperSourceBits_eq_semantic
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) :
    strongSpernerRestrictedPaperSourceBits C hN hM =
      pureCircuitBits (strongSpernerRestrictedPaperCircuit C hN hM) := by
  change (strongSpernerPaperCircuitFin C hN hM).pureFanoutWord =
    (strongSpernerPaperCircuit C hN hM).pureFanoutWord
  exact congrArg (fun raw => raw.pureFanoutWord) (strongSpernerPaperCircuitFin_eq C hN hM)

/-- The encoded raw paper circuit before the generic fanout
compiler. This is the natural boundary between the manuscript's gate
construction and the reusable restricted-source transformer. -/
def strongSpernerRawPaperSourceBits
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) : List Bool :=
  pureCircuitBits (strongSpernerPaperCircuitFin C hN hM)

/-- The generic total word transform applied to the raw paper word
produces exactly the concrete restricted paper word. -/
theorem strongSpernerRawPaperSourceBits_fanout
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) :
    pureFanoutWordTransform
        (strongSpernerRawPaperSourceBits C hN hM) =
      strongSpernerRestrictedPaperSourceBits C hN hM := by
  rw [strongSpernerRawPaperSourceBits,
    pureFanoutWordTransform_on_promised_circuit
      (strongSpernerPaperCircuitFin C hN hM)
      (strongSpernerPaperCircuitFin_producerWellFormed
        C hN hM)]
  rfl

/-- The produced word decodes to the intended restricted circuit. -/
theorem strongSpernerRestrictedPaperSourceBits_decode
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) :
    decodePureCircuitWord
      (strongSpernerRestrictedPaperSourceBits C hN hM) =
      some (⟨_, _, strongSpernerRestrictedPaperCircuitFin
        C hN hM⟩ : PackedPureCircuit) := by
  exact decodePureCircuitWord_roundtrip _

/-- The concrete paper word belongs to the restricted
Pure-Circuit source language used by the market reduction. -/
theorem strongSpernerRestrictedPaperSourceBits_restricted
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) :
    IsRestrictedPureCircuitWord
      (strongSpernerRestrictedPaperSourceBits C hN hM) := by
  let D := strongSpernerRestrictedPaperCircuitFin C hN hM
  refine ⟨_, _, D,
    strongSpernerRestrictedPaperCircuitFin_wellFormed
      C hN hM, ?_⟩
  exact strongSpernerRestrictedPaperSourceBits_decode C hN hM

/-- Every solution of the executable restricted source yields a
StrongSperner answer word. -/
theorem strongSpernerRestrictedPaperCircuitFin_answer_sound
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (closedValue : Fin (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount →
      PureValue)
    (hclosed : (strongSpernerRestrictedPaperCircuitFin
      C hN hM).IsSolution closedValue) :
    (C.promisedLabel hM).IsTwoSignAnswerWord
      (C.restrictedPaperAnswerWord hN hM
        (fun i => closedValue
          (i.cast (strongSpernerRestrictedPaperWireCount_eq C hN hM).symm))) :=
  C.restrictedPaperAnswerWord_sound hN hM _
    ((strongSpernerRestrictedPaperCircuitFin_solution_iff C hN hM closedValue).mp hclosed)

end FairDivision.FE.Hardness
