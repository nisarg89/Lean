import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Decoding.HardnessThresholdWordRelation
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Accounts.HardnessThresholdPureCircuitBridge
import Algorithms.Complexity.PureCircuit.Representation.HardnessPureCircuitWordCodec
import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitAnswerWord
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitTaggedSizeBudget
import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitProducerWellFormed
import Algorithms.Complexity.PureCircuit.Representation.HardnessPureCircuitWordSize

/-!
# Boolean-word Pure-Circuit-to-threshold reduction

The finite circuit gadget is serialized as a dense threshold graph. A
necessary wire-count guard makes the instance map small on arbitrary input
words. The answer map parses any rational threshold answer word, classifies the original
wire vertices by rational comparisons, and emits the corresponding circuit
assignment word. Both maps are total on Boolean words. Their exact
roundtrips and all-answer semantic soundness are proved here. The uniform
polynomial cost of these maps is a separate machine proof.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Total threshold-graph instance transform. Malformed circuit words map
to the empty word. -/
def pureCircuitToThresholdWord (circuitWord : List Bool) : List Bool :=
  match decodePureCircuitWord circuitWord with
  | none => []
  | some ⟨n, m, C⟩ =>
      if n ≤ 2 * m ∧ m ≤ circuitWord.length then
        thresholdGraphBits (thresholdGraphOfPureCircuit C)
      else []

/-- A canonical circuit word produces exactly its four-slot threshold
gadget graph. -/
theorem pureCircuitToThresholdWord_on_canonical
    {n m : ℕ} (C : PureCircuit n m)
    (hC : C.WellFormed) :
    pureCircuitToThresholdWord (pureCircuitBits C) =
      thresholdGraphBits (thresholdGraphOfPureCircuit C) := by
  have hsize : n ≤ 2 * m :=
    C.raw_wire_count_le_twice_gates
      (C.producerWellFormed_of_wellFormed hC)
  have hbits : m ≤ (pureCircuitBits C).length :=
    gate_count_le_pureCircuitBits_length C
  simp [pureCircuitToThresholdWord,
    decodePureCircuitWord_roundtrip, hsize, hbits]

/-- The total answer transform parses the source circuit and the complete
threshold answer. On a valid answer it returns the three-valued assignment
of the original circuit wires; malformed words map to the empty word. -/
def thresholdToPureCircuitAnswerWord
    (words : List Bool × List Bool) : List Bool :=
  match decodePureCircuitWord words.1 with
  | none => []
  | some ⟨n, m, C⟩ =>
      match decodeThresholdAnswerPrefix (n + m * 4) words.2 with
      | some (z, []) =>
          pureAssignmentBits n (fun v =>
            thresholdDecodeRational thresholdTolerance
              (z (thresholdGadgetVertexEquiv n m (thresholdOriginal v))))
      | _ => []

/-- Exact canonical answer-map equation, independent of whether the
reported rational vector actually satisfies the threshold game. -/
theorem thresholdToPureCircuitAnswerWord_on_canonical
    {n m : ℕ} (C : PureCircuit n m)
    (z : Fin (n + m * 4) → ℚ) :
    thresholdToPureCircuitAnswerWord
      (pureCircuitBits C, thresholdAnswerBits z) =
        pureAssignmentBits n (fun v =>
          thresholdDecodeRational thresholdTolerance
            (z (thresholdGadgetVertexEquiv n m (thresholdOriginal v)))) := by
  have roundtrip := decodeThresholdAnswerPrefix_append z []
  simp only [List.append_nil] at roundtrip
  simp [thresholdToPureCircuitAnswerWord,roundtrip,
    decodePureCircuitWord_roundtrip,
    decodeThresholdAnswerPrefix_append]

/-- Every accepted threshold answer to a promised source circuit becomes
an accepted source-circuit solution word. The statement quantifies over all
threshold answer words, as a search reduction requires. -/
theorem thresholdToPureCircuitAnswerWord_sound
    {n m : ℕ} (C : PureCircuit n m)
    (hpositive : 0 < n + m * 4) (hC : C.WellFormed)
    (thresholdAnswerWord : List Bool)
    (hanswer : thresholdWordRelation
      (pureCircuitToThresholdWord (pureCircuitBits C))
      thresholdAnswerWord) :
    C.IsSolutionWord
      (thresholdToPureCircuitAnswerWord
        (pureCircuitBits C, thresholdAnswerWord)) := by
  rw [pureCircuitToThresholdWord_on_canonical C hC] at hanswer
  obtain ⟨z, hdecode, hsolution⟩ :=
    thresholdWordRelation_answer_of_canonical
      (thresholdGraphOfPureCircuit C) thresholdAnswerWord hanswer
  let y : Fin n → PureValue := fun v =>
    thresholdDecodeRational thresholdTolerance
      (z (thresholdGadgetVertexEquiv n m (thresholdOriginal v)))
  have hy : C.IsSolution y :=
    thresholdRationalGraphSolution_pureCircuit C z hC hsolution
  refine ⟨y, ?_, hy⟩
  simp [thresholdToPureCircuitAnswerWord,
    decodePureCircuitWord_roundtrip, hdecode, y]

/-- The canonical output graph meets the FE threshold source's degree
promise whenever the restricted source circuit is well formed and nonempty. -/
theorem pureCircuitToThresholdWord_sourcePromise
    {n m : ℕ} (C : PureCircuit n m)
    (hpositive : 0 < n + m * 4) (hC : C.WellFormed) :
    ∃ G : ThresholdGraph (n + m * 4),
      pureCircuitToThresholdWord (pureCircuitBits C) =
        thresholdGraphBits G ∧ G.IsAdmissible := by
  exact ⟨thresholdGraphOfPureCircuit C,
    pureCircuitToThresholdWord_on_canonical C hC,
    thresholdGraphOfPureCircuit_isAdmissible C hpositive hC⟩

end FairDivision.FE.Hardness
