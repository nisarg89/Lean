import Algorithms.Complexity.BooleanCircuits.HardnessPublicAnswerPairData
import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitAnswerWord

/-!
# Word-level fanout search reduction

Both instance and answer maps below are total functions on Boolean words.
The instance map emits a proved restricted circuit on each promised raw
input. The answer map returns the old-wire assignment word when the target
answer parses; malformed source or answer words map to the empty word.
No statement here proves either function polynomial-time computable.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

attribute [local instance] pureGateWellFormedDecidable pureProducerWellFormedDecidable

/-- Total answer-word transform, including malformed input behavior. -/
def pureFanoutAnswerWordTransform
    (words : List Bool × List Bool) : List Bool :=
  match decodePureCircuitWord words.1 with
  | none => []
  | some ⟨n, gates, C⟩ =>
      if n ≤ 2 * gates then
        if C.ProducerWellFormed then
          (C.pureFanoutAnswerWordDecode words.2).getD []
        else []
      else []

/-- On valid promised source words and serialized target assignments,
the total answer map is exactly the old-wire restriction. -/
theorem pureFanoutAnswerWordTransform_on_assignment
    {n gates : ℕ} (C : PureCircuit n gates)
    (hC : C.ProducerWellFormed)
    (x : Fin C.fanoutClosedWireCount → PureValue) :
    pureFanoutAnswerWordTransform
        (pureCircuitBits C,
          pureAssignmentBits C.fanoutClosedWireCount x) =
      pureAssignmentBits n (fun u =>
        x ((C.closedWireCode C.slotCode) (C.oldTag u))) := by
  have hsize : n ≤ 2 * gates := C.raw_wire_count_le_twice_gates hC
  simp [pureFanoutAnswerWordTransform,
    decodePureCircuitWord_roundtrip, hsize, hC,
    C.pureFanoutAnswerWordDecode_on_assignment]

/-- The word-level search-reduction law. Every serialized solution of
the emitted restricted circuit is mapped to a serialized raw solution. -/
theorem pureFanoutWordSearchReduction_sound
    {n gates : ℕ} (C : PureCircuit n gates)
    (hC : C.ProducerWellFormed)
    (x : Fin C.fanoutClosedWireCount → PureValue)
    (hx : C.closedCircuit.IsSolution x) :
    pureFanoutWordTransform (pureCircuitBits C) =
        pureCircuitBits C.closedCircuit ∧
      ∃ y : Fin n → PureValue,
        pureFanoutAnswerWordTransform
            (pureCircuitBits C,
              pureAssignmentBits C.fanoutClosedWireCount x) =
          pureAssignmentBits n y ∧
        C.IsSolution y := by
  refine ⟨pureFanoutWordTransform_on_promised_circuit C hC, ?_⟩
  exact ⟨(fun u =>
    x ((C.closedWireCode C.slotCode) (C.oldTag u))),
    pureFanoutAnswerWordTransform_on_assignment C hC x,
    C.closedCircuit_solution_decodes hC x hx⟩

/-- Every canonical answer word for the emitted expanded circuit
becomes a canonical answer word for the raw circuit. This quantifies over
all target answers, rather than assuming a selected expanded assignment. -/
theorem pureFanoutWordSearchReduction_answer_relation
    {n gates : ℕ} (C : PureCircuit n gates)
    (hC : C.ProducerWellFormed)
    {answer : List Bool}
    (hAnswer : C.closedCircuit.IsSolutionWord answer) :
    C.IsSolutionWord
      (pureFanoutAnswerWordTransform (pureCircuitBits C, answer)) := by
  obtain ⟨x, rfl, hx⟩ := hAnswer
  refine ⟨(fun u =>
    x ((C.closedWireCode C.slotCode) (C.oldTag u))), ?_,
    C.closedCircuit_solution_decodes hC x hx⟩
  exact pureFanoutAnswerWordTransform_on_assignment C hC x

/-- The exact pinned Mathlib endpoint required for the answer-word map.
There is no inhabitant asserted here. A future proof must construct a
finite two-tape machine and a polynomial step bound. -/
abbrev PureFanoutAnswerWordTransformPolytime :=
  Turing.TM2ComputableInPolyTime
    pureFanoutAnswerPairBits
    (id : List Bool → List Bool)
    pureFanoutAnswerWordTransform

end FairDivision.FE.Hardness
