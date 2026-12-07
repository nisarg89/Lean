import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Decoding.HardnessThresholdOffsetWordReduction
import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphAdmissibilityDecision
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Decoding.HardnessThresholdHZWordTransform

/-!
# Total semantic word maps for the deterministically indexed FE market

Malformed graph words map to an empty word. Canonical admissible graphs map
to the explicit prefix-block valuation table, and every accepted HZ answer
maps through the corresponding price permutation.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Total graph-to-HZ instance map with deterministic market numbering. -/
def thresholdGraphWordToOffsetHZMarketWord
    (s : ThresholdMarketScale) (graphWord : List Bool) : List Bool :=
  match decodeThresholdGraphPrefix graphWord with
    | some ⟨n, (G, [])⟩ =>
        if hG : G.IsAdmissible then
          if n ≤ graphWord.length then
            FairDivision.FE.rationalInstanceBits
              (s.marketValueFinOffset G hG)
          else []
        else []
    | _ => []

/-- Canonical admissible graph words produce the intended table. -/
theorem thresholdGraphWordToOffsetHZMarketWord_on_canonical
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible) :
    thresholdGraphWordToOffsetHZMarketWord s (thresholdGraphBits G) =
      FairDivision.FE.rationalInstanceBits
        (s.marketValueFinOffset G hG) := by
  classical
  have hbits := thresholdGraphBits_vertex_le_length G
  have hdecode : decodeThresholdGraphPrefix (thresholdGraphBits G) =
      some ⟨n, (G, [])⟩ := by
    simpa only [List.append_nil] using decodeThresholdGraphPrefix_append G []
  simp [thresholdGraphWordToOffsetHZMarketWord,
    hdecode, hG, hbits]

/-- Total answer map for the deterministically numbered HZ market. -/
def offsetHZToThresholdAnswerWord
    (s : ThresholdMarketScale)
    (words : List Bool × List Bool) : List Bool :=
  match decodeThresholdGraphPrefix words.1 with
    | some ⟨n, (G, [])⟩ =>
        if hG : G.IsAdmissible then
          if n ≤ words.1.length then
            (s.thresholdAnswerWordOfHZOffset G hG words.2).getD []
          else []
        else []
    | _ => []

/-- The total map agrees with the typed price decoder on canonical graph
words. -/
theorem offsetHZToThresholdAnswerWord_on_canonical
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (hzAnswerWord : List Bool) :
    offsetHZToThresholdAnswerWord s
      (thresholdGraphBits G, hzAnswerWord) =
      (s.thresholdAnswerWordOfHZOffset G hG hzAnswerWord).getD [] := by
  classical
  have hbits := thresholdGraphBits_vertex_le_length G
  have hdecode : decodeThresholdGraphPrefix (thresholdGraphBits G) =
      some ⟨n, (G, [])⟩ := by
    simpa only [List.append_nil] using decodeThresholdGraphPrefix_append G []
  simp [offsetHZToThresholdAnswerWord,
    hdecode, hG, hbits]

/-- The canonical deterministic valuation word satisfies the exact HZ
input promise. -/
theorem thresholdGraphWordToOffsetHZMarketWord_sourcePromise
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible) :
    ∃ u : Fin (s.marketSize G) → Fin (s.marketSize G) → ℚ,
      thresholdGraphWordToOffsetHZMarketWord s
        (thresholdGraphBits G) =
          FairDivision.FE.rationalInstanceBits u ∧
      RestrictedHZThreeValuePromise u := by
  exact ⟨s.marketValueFinOffset G hG,
    thresholdGraphWordToOffsetHZMarketWord_on_canonical s G hG,
    s.marketValueFinOffset_sourcePromise G hG⟩

/-- Every accepted answer to the canonical prefix-block market word
produces a valid threshold solution under the local price theorem. -/
theorem offsetHZToThresholdAnswerWord_sound
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (ζ : ℚ) (hzAnswerWord : List Bool)
    (haccepted : restrictedHZThreeValueWordRelation ζ
      (thresholdGraphWordToOffsetHZMarketWord s
        (thresholdGraphBits G)) hzAnswerWord)
    (hlocal : ∀ (x : Fin (s.marketSize G) →
        Fin (s.marketSize G) → ℚ)
      (p : Fin (s.marketSize G) → ℚ),
      IsRestrictedApproxHZRational (ζ : ℝ)
        (s.marketValueFin G hG) x p →
      ∀ v : Fin n,
        s.LocalThresholdImplications G hG
          (thresholdTolerance : ℝ) (fun g => (p g : ℝ)) v) :
    thresholdWordRelation (thresholdGraphBits G)
      (offsetHZToThresholdAnswerWord s
        (thresholdGraphBits G, hzAnswerWord)) := by
  rw [thresholdGraphWordToOffsetHZMarketWord_on_canonical
    s G hG] at haccepted
  obtain ⟨thresholdAnswerWord, hdecode, hsolution⟩ :=
    s.thresholdMarketWordOffset_allAnswersSound G hG ζ
      hzAnswerWord haccepted hlocal
  rw [offsetHZToThresholdAnswerWord_on_canonical s G hG,
    hdecode]
  exact hsolution

end FairDivision.FE.Hardness
