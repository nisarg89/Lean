import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Decoding.HardnessThresholdWordReductionSemantic

/-!
# Total Boolean-word maps for the threshold-to-HZ market reduction

These maps specify malformed-input behavior and agree with the typed
threshold-market construction on every canonical admissible graph word. The
mathematical market indexing currently uses a finite equivalence chosen from
cardinality, so this semantic specification is noncomputable. A costed
explicit offset indexing must replace that equivalence for the final FP
certificate. No polynomial-time claim is made here.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Total semantic instance transform on graph words. -/
noncomputable def thresholdGraphWordToHZMarketWord
    (s : ThresholdMarketScale) (graphWord : List Bool) : List Bool := by
  classical
  exact match decodeThresholdGraphPrefix graphWord with
    | some ⟨n, (G, [])⟩ =>
        if hG : G.IsAdmissible then
          if n ≤ graphWord.length then
            FairDivision.FE.rationalInstanceBits
              (s.marketValueFinRat G hG)
          else []
        else []
    | _ => []

/-- Every canonical admissible threshold graph maps to exactly the
three-value market valuation word of the manuscript. -/
theorem thresholdGraphWordToHZMarketWord_on_canonical
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible) :
    thresholdGraphWordToHZMarketWord s (thresholdGraphBits G) =
      FairDivision.FE.rationalInstanceBits
        (s.marketValueFinRat G hG) := by
  classical
  have hbits := thresholdGraphBits_vertex_le_length G
  have hdecode : decodeThresholdGraphPrefix (thresholdGraphBits G) =
      some ⟨n, (G, [])⟩ := by
    simpa only [List.append_nil] using decodeThresholdGraphPrefix_append G []
  simp [thresholdGraphWordToHZMarketWord,
    hdecode, hG, hbits]

/-- Total semantic HZ-answer transform on a pair of Boolean words. -/
noncomputable def hzToThresholdAnswerWord
    (s : ThresholdMarketScale)
    (words : List Bool × List Bool) : List Bool := by
  classical
  exact match decodeThresholdGraphPrefix words.1 with
    | some ⟨n, (G, [])⟩ =>
        if hG : G.IsAdmissible then
          if n ≤ words.1.length then
            (s.thresholdAnswerWordOfHZ G hG words.2).getD []
          else []
        else []
    | _ => []

/-- On a canonical admissible graph word, the total answer map is exactly
the price decoder of that graph's explicit market. -/
theorem hzToThresholdAnswerWord_on_canonical
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (hzAnswerWord : List Bool) :
    hzToThresholdAnswerWord s (thresholdGraphBits G, hzAnswerWord) =
      (s.thresholdAnswerWordOfHZ G hG hzAnswerWord).getD [] := by
  classical
  have hbits := thresholdGraphBits_vertex_le_length G
  have hdecode : decodeThresholdGraphPrefix (thresholdGraphBits G) =
      some ⟨n, (G, [])⟩ := by
    simpa only [List.append_nil] using decodeThresholdGraphPrefix_append G []
  simp [hzToThresholdAnswerWord,
    hdecode, hG, hbits]

/-- The canonical instance map lands in the promised restricted-HZ class. -/
theorem thresholdGraphWordToHZMarketWord_sourcePromise
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible) :
    ∃ u : Fin (s.marketSize G) → Fin (s.marketSize G) → ℚ,
      thresholdGraphWordToHZMarketWord s (thresholdGraphBits G) =
        FairDivision.FE.rationalInstanceBits u ∧
      RestrictedHZThreeValuePromise u := by
  exact ⟨s.marketValueFinRat G hG,
    thresholdGraphWordToHZMarketWord_on_canonical s G hG,
    s.marketValueFinRat_sourcePromise_complete G hG⟩

/-- Every accepted HZ answer for a canonical admissible threshold graph
maps to a valid threshold word, conditional on the local price theorem. -/
theorem hzToThresholdAnswerWord_sound
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (ζ : ℚ) (hzAnswerWord : List Bool)
    (haccepted : restrictedHZThreeValueWordRelation ζ
      (thresholdGraphWordToHZMarketWord s (thresholdGraphBits G))
      hzAnswerWord)
    (hlocal : ∀ (x : Fin (s.marketSize G) →
        Fin (s.marketSize G) → ℚ)
      (p : Fin (s.marketSize G) → ℚ),
      IsRestrictedApproxHZRational (ζ : ℝ)
        (s.marketValueFin G hG) x p →
      ∀ v : Fin n,
        s.LocalThresholdImplications G hG
          (thresholdTolerance : ℝ) (fun g => (p g : ℝ)) v) :
    thresholdWordRelation (thresholdGraphBits G)
      (hzToThresholdAnswerWord s
        (thresholdGraphBits G, hzAnswerWord)) := by
  rw [thresholdGraphWordToHZMarketWord_on_canonical
    s G hG] at haccepted
  obtain ⟨thresholdAnswerWord, hdecode, hsolution⟩ :=
    s.thresholdMarketWord_allAnswersSound G hG ζ
      hzAnswerWord haccepted hlocal
  rw [hzToThresholdAnswerWord_on_canonical s G hG,
    hdecode]
  exact hsolution

end FairDivision.FE.Hardness
