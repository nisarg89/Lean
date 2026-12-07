import Algorithms.Complexity.PureCircuit.Representation.HardnessPureCircuitWordFanoutReduction
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitTaggedSizeBudget
import Mathlib.Computability.TuringMachine.Computable

/-!
# Total word transform for the Pure-Circuit fanout reduction

Malformed circuit words and words whose parsed circuit violates the raw
producer promise map to the expansion of the empty raw circuit. Valid
promised words map to the concrete fanout-expanded circuit from the tagged
array. This file specifies a total Boolean-word function and its semantic
reduction theorem. It does not construct a Turing machine or prove a
polynomial time bound for evaluating the function.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A raw circuit with no wires or gates, used to give invalid words a
well-defined target. -/
def emptyRawPureCircuit : PureCircuit 0 0 where
  gate := Fin.elim0

/-- The fallback circuit satisfies the raw producer promise vacuously. -/
theorem emptyRawPureCircuit_producerWellFormed :
    emptyRawPureCircuit.ProducerWellFormed := by
  constructor
  · intro g
    exact Fin.elim0 g
  · intro u
    exact Fin.elim0 u

/-- The gate promise is decidable by inspecting its finite gate constructor. -/
local instance pureGateWellFormedDecidable {n : ℕ} (g : PureGate n) :
    Decidable g.WellFormed := by
  cases g <;> unfold PureGate.WellFormed <;> infer_instance

/-- All quantifiers in the producer promise range over explicit finite types. -/
local instance pureProducerWellFormedDecidable {n gates : ℕ}
    (C : PureCircuit n gates) : Decidable C.ProducerWellFormed := by
  unfold PureCircuit.ProducerWellFormed ExistsUnique
  infer_instance

/-- Total transformation on Boolean words. A necessary `n ≤ 2·gates` guard is checked first, then the raw producer
promise on the decoded finite gate table. This mathematical function has
no asserted machine-time bound. -/
def pureFanoutWordTransform (bits : List Bool) : List Bool :=
  match decodePureCircuitWord bits with
  | none => emptyRawPureCircuit.pureFanoutWord
  | some ⟨n, gates, C⟩ =>
      if n ≤ 2 * gates then
        if C.ProducerWellFormed then C.pureFanoutWord
        else emptyRawPureCircuit.pureFanoutWord
      else emptyRawPureCircuit.pureFanoutWord

/-- On an encoded raw instance satisfying the producer promise, the total
word transform emits exactly the concrete expanded-circuit encoding. -/
theorem pureFanoutWordTransform_on_promised_circuit
    {n gates : ℕ} (C : PureCircuit n gates)
    (hC : C.ProducerWellFormed) :
    pureFanoutWordTransform (pureCircuitBits C) = C.pureFanoutWord := by
  have hsize : n ≤ 2 * gates := C.raw_wire_count_le_twice_gates hC
  simp [pureFanoutWordTransform,
    decodePureCircuitWord_roundtrip, hsize, hC]

/-- The promised-input word reduction, with both target validity and
solution decoding stated explicitly. It is a search-reduction theorem,
not a polynomial-time theorem. -/
theorem pureFanoutWordTransform_reduction_sound
    {n gates : ℕ} (C : PureCircuit n gates)
    (hC : C.ProducerWellFormed) :
    pureFanoutWordTransform (pureCircuitBits C) = C.pureFanoutWord ∧
      decodePureCircuitWord C.pureFanoutWord =
        some (⟨C.fanoutClosedWireCount,
          C.fanoutClosedGateCount, C.closedCircuit⟩ : PackedPureCircuit) ∧
      C.closedCircuit.WellFormed ∧
      ∀ x : Fin C.fanoutClosedWireCount → PureValue,
        C.closedCircuit.IsSolution x →
          C.IsSolution (fun u =>
            x ((C.closedWireCode C.slotCode) (C.oldTag u))) := by
  exact ⟨pureFanoutWordTransform_on_promised_circuit C hC,
    C.pureFanoutWord_reduction_sound hC⟩

/-- A Boolean word denotes a restricted Pure-Circuit when it parses
exactly to a locally well-formed one-producer/one-consumer gate table. -/
def IsRestrictedPureCircuitWord (bits : List Bool) : Prop :=
  ∃ (n gates : ℕ) (C : PureCircuit n gates),
    C.WellFormed ∧
      decodePureCircuitWord bits =
        some (⟨n, gates, C⟩ : PackedPureCircuit)

/-- The total transform emits a syntactically valid restricted circuit
even when its source word is malformed or violates the raw promise. -/
theorem pureFanoutWordTransform_always_restricted (bits : List Bool) :
    IsRestrictedPureCircuitWord (pureFanoutWordTransform bits) := by
  unfold IsRestrictedPureCircuitWord
  cases hdecode : decodePureCircuitWord bits with
  | none =>
      refine ⟨emptyRawPureCircuit.fanoutClosedWireCount,
        emptyRawPureCircuit.fanoutClosedGateCount,
        emptyRawPureCircuit.closedCircuit,
        emptyRawPureCircuit.closedCircuit_wellFormed
          emptyRawPureCircuit_producerWellFormed, ?_⟩
      simpa [pureFanoutWordTransform, hdecode] using
        emptyRawPureCircuit.decodePureFanoutWord
  | some packed =>
      rcases packed with ⟨n, gates, C⟩
      by_cases hsize : n ≤ 2 * gates
      · by_cases hC : C.ProducerWellFormed
        · refine ⟨C.fanoutClosedWireCount,
            C.fanoutClosedGateCount, C.closedCircuit,
            C.closedCircuit_wellFormed hC, ?_⟩
          simpa [pureFanoutWordTransform, hdecode, hsize, hC] using
            C.decodePureFanoutWord
        · refine ⟨emptyRawPureCircuit.fanoutClosedWireCount,
            emptyRawPureCircuit.fanoutClosedGateCount,
            emptyRawPureCircuit.closedCircuit,
            emptyRawPureCircuit.closedCircuit_wellFormed
              emptyRawPureCircuit_producerWellFormed, ?_⟩
          simpa [pureFanoutWordTransform, hdecode, hsize, hC] using
            emptyRawPureCircuit.decodePureFanoutWord
      · refine ⟨emptyRawPureCircuit.fanoutClosedWireCount,
          emptyRawPureCircuit.fanoutClosedGateCount,
          emptyRawPureCircuit.closedCircuit,
          emptyRawPureCircuit.closedCircuit_wellFormed
            emptyRawPureCircuit_producerWellFormed, ?_⟩
        simpa [pureFanoutWordTransform, hdecode, hsize] using
          emptyRawPureCircuit.decodePureFanoutWord

/-- The precise Mathlib machine-level cost obligation for the total
Boolean-word transform. No inhabitant is asserted in this file. -/
abbrev PureFanoutWordTransformPolytime :=
  Turing.TM2ComputableInPolyTime
    (id : List Bool → List Bool)
    (id : List Bool → List Bool)
    pureFanoutWordTransform

end FairDivision.FE.Hardness
