import Mathlib.Data.List.GetD
import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphWordCodec
import ArithmeticPrograms.Rational.RationalEntryListStream

/-!
# Boolean-word threshold search problem

A threshold answer is a known-length stream of rational values in vertex
order. The graph word supplies its length. The resulting semantic relation
uses the same finite rational comparisons as the manuscript's threshold
predicate. This file writes the source relation and its canonical witness
law; the PPAD reduction and time bounds are separate tasks.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Write one rational threshold coordinate per vertex. -/
def thresholdAnswerBits {n : ℕ} (z : Fin n → ℚ) : List Bool :=
  FairDivision.FE.rationalEntriesBits (List.ofFn z)

/-- Parse n rational coordinates and preserve a trailing suffix. -/
def decodeThresholdAnswerPrefix (n : ℕ) (bits : List Bool) :
    Option ((Fin n → ℚ) × List Bool) := do
  let (entries, tail) ← FairDivision.FE.decodeRationalEntries n bits
  pure ((fun v => entries.getD v.val 0), tail)

/-- The answer stream recovers the original rational coordinate function. -/
theorem decodeThresholdAnswerPrefix_append {n : ℕ}
    (z : Fin n → ℚ) (tail : List Bool) :
    decodeThresholdAnswerPrefix n (thresholdAnswerBits z ++ tail) =
      some (z, tail) := by
  have hlen : (List.ofFn z).length = n := by simp
  have hget : (fun v : Fin n => (List.ofFn z).getD v.val 0) = z := by
    funext v
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact v.isLt)]
    simp
  have hdecode := FairDivision.FE.decodeRationalEntries_append
    (List.ofFn z) tail
  rw [hlen] at hdecode
  unfold decodeThresholdAnswerPrefix thresholdAnswerBits
  rw [hdecode]
  simp [hget]

/-- The threshold problem as a relation on two Boolean words. The graph
must satisfy the finite degree promise; the rational answer is checked by
its exact, executable comparison predicate. -/
def thresholdWordRelation (graphWord answerWord : List Bool) : Prop :=
  ∃ (n : ℕ) (G : ThresholdGraph n) (z : Fin n → ℚ),
    decodeThresholdGraphPrefix graphWord = some ⟨n, (G, [])⟩ ∧
    G.IsAdmissible ∧
    decodeThresholdAnswerPrefix n answerWord = some (z, []) ∧
    G.checkRationalThresholdSolution thresholdTolerance z = true

/-- Every canonical rational solution of an admissible graph supplies an
accepted threshold answer word. -/
theorem thresholdWordRelation_of_rational_solution {n : ℕ}
    (G : ThresholdGraph n) (z : Fin n → ℚ)
    (hG : G.IsAdmissible)
    (hz : G.IsRationalThresholdSolution thresholdTolerance z) :
    thresholdWordRelation (thresholdGraphBits G) (thresholdAnswerBits z) := by
  refine ⟨n, G, z, ?_, hG, ?_, ?_⟩
  · simpa using decodeThresholdGraphPrefix_append G []
  · simpa using decodeThresholdAnswerPrefix_append z []
  · apply (G.checkRationalThresholdSolution_eq_true_iff
      thresholdTolerance z).2
    exact (G.rationalThresholdSolution_exact_iff_real
      thresholdTolerance z).2 hz

end FairDivision.FE.Hardness

namespace FairDivision.FE.Hardness

/-- Every accepted answer for the canonical graph word decodes to a
rational threshold solution of that exact graph. -/
theorem thresholdWordRelation_answer_of_canonical {n : ℕ}
    (G : ThresholdGraph n) (answerWord : List Bool)
    (hanswer : thresholdWordRelation
      (thresholdGraphBits G) answerWord) :
    ∃ z : Fin n → ℚ,
      decodeThresholdAnswerPrefix n answerWord = some (z, []) ∧
      G.IsRationalThresholdSolution thresholdTolerance z := by
  obtain ⟨m, H, z, hparse, _, hdecode, hcheck⟩ := hanswer
  have hcanonical : decodeThresholdGraphPrefix
      (thresholdGraphBits G) = some ⟨n, (G, [])⟩ := by
    simpa using decodeThresholdGraphPrefix_append G []
  rw [hcanonical] at hparse
  have hsame : (⟨n, (G, [])⟩ :
      Σ k : ℕ, ThresholdGraph k × List Bool) =
      ⟨m, (H, [])⟩ := Option.some.inj hparse
  cases hsame
  refine ⟨z, hdecode, ?_⟩
  exact (G.rationalThresholdSolution_exact_iff_real
    thresholdTolerance z).1
      ((G.checkRationalThresholdSolution_eq_true_iff
        thresholdTolerance z).1 hcheck)

end FairDivision.FE.Hardness
