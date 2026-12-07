import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Accounts.HardnessThresholdRationalPriceDecoder
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketUnitOption
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Decoding.HardnessThresholdWordRelation

/-!
# Semantic word-level threshold-to-HZ reduction

This is the manuscript's direction of search reduction: build the explicit
three-value market from a threshold graph, accept any valid restricted-HZ
answer for that market, and decode its prices into a threshold answer. The
mathematical all-answer soundness statement is conditional only on the
remaining local price implication theorem. The implementation and costed
version of the finite word maps is a separate source-writing task.

No solver for restricted HZ is selected here: the decoder works for every
accepted answer word, which is the quantifier required by a search reduction.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Price-only answer map from any rational HZ word to a rational threshold
word. Invalid HZ words have no output. -/
noncomputable def thresholdAnswerWordOfHZ (hG : G.IsAdmissible)
    (hzAnswerWord : List Bool) : Option (List Bool) :=
  match decodeHZGridWitnessRational (s.marketSize G) hzAnswerWord with
  | none => none
  | some (_, p) =>
      some (thresholdAnswerBits (s.decodeThresholdRat G hG p))

/-- The group-minimum decoder is sound for every valid HZ answer of the
canonical threshold market, provided the local market-price implications
hold for every restricted-HZ equilibrium of that market. -/
theorem thresholdAnswerWordOfHZ_sound
    (hG : G.IsAdmissible) (ζ : ℚ)
    (hzAnswerWord : List Bool)
    (hanswer : IsRestrictedHZAnswerWordFor ζ
      (s.marketValueFinRat G hG) hzAnswerWord)
    (hlocal : ∀ (x : Fin (s.marketSize G) →
        Fin (s.marketSize G) → ℚ)
      (p : Fin (s.marketSize G) → ℚ),
      IsRestrictedApproxHZRational (ζ : ℝ)
        (s.marketValueFin G hG) x p →
      ∀ v : Fin n,
        s.LocalThresholdImplications G hG
          (thresholdTolerance : ℝ) (fun g => (p g : ℝ)) v) :
    ∃ thresholdAnswerWord : List Bool,
      s.thresholdAnswerWordOfHZ G hG hzAnswerWord =
        some thresholdAnswerWord ∧
      thresholdWordRelation (thresholdGraphBits G)
        thresholdAnswerWord := by
  obtain ⟨x, p, hdecode, hHZ⟩ := hanswer
  let z : Fin n → ℚ := s.decodeThresholdRat G hG p
  have hHZmarket : IsRestrictedApproxHZRational (ζ : ℝ)
      (s.marketValueFin G hG) x p := by
    simpa only [marketValueFinRat_cast] using hHZ
  have hsolution : G.IsRationalThresholdSolution
      thresholdTolerance z := by
    exact s.rationalThresholdSolution_of_localImplications G hG
      thresholdTolerance p (hlocal x p hHZmarket)
  refine ⟨thresholdAnswerBits z, ?_, ?_⟩
  · simp only [thresholdAnswerWordOfHZ, hdecode, z]
  · exact thresholdWordRelation_of_rational_solution G z hG hsolution

/-- The canonical source-market word meets the promised HZ input class.
This is the input-law side of the word reduction. -/
theorem thresholdMarketWord_sourcePromise
    (hG : G.IsAdmissible) :
    ∃ (u : Fin (s.marketSize G) →
      Fin (s.marketSize G) → ℚ),
      FairDivision.FE.decodeRationalInstancePrefix
        (FairDivision.FE.rationalInstanceBits u) =
          some ⟨s.marketSize G, s.marketSize G, (u, [])⟩ ∧
      RestrictedHZThreeValuePromise u := by
  refine ⟨s.marketValueFinRat G hG, ?_,
    s.marketValueFinRat_sourcePromise_complete G hG⟩
  simpa using
    (FairDivision.FE.decodeRationalInstancePrefix_append
      (s.marketValueFinRat G hG) [])

/-- All-answer soundness after the canonical source word is parsed. The
local price theorem remains the single explicit mathematical premise. -/
theorem thresholdMarketWord_allAnswersSound
    (hG : G.IsAdmissible) (ζ : ℚ)
    (hzAnswerWord : List Bool)
    (haccepted : restrictedHZThreeValueWordRelation ζ
      (FairDivision.FE.rationalInstanceBits
        (s.marketValueFinRat G hG)) hzAnswerWord)
    (hlocal : ∀ (x : Fin (s.marketSize G) →
        Fin (s.marketSize G) → ℚ)
      (p : Fin (s.marketSize G) → ℚ),
      IsRestrictedApproxHZRational (ζ : ℝ)
        (s.marketValueFin G hG) x p →
      ∀ v : Fin n,
        s.LocalThresholdImplications G hG
          (thresholdTolerance : ℝ) (fun g => (p g : ℝ)) v) :
    ∃ thresholdAnswerWord : List Bool,
      s.thresholdAnswerWordOfHZ G hG hzAnswerWord =
        some thresholdAnswerWord ∧
      thresholdWordRelation (thresholdGraphBits G)
        thresholdAnswerWord := by
  obtain ⟨x, p, hdecode, hHZ⟩ :=
    restrictedHZThreeValueWordRelation_answer_of_canonical ζ
      (s.marketValueFinRat G hG) hzAnswerWord haccepted
  exact s.thresholdAnswerWordOfHZ_sound G hG ζ hzAnswerWord
    ⟨x, p, hdecode, hHZ⟩ hlocal

end ThresholdMarketScale
end FairDivision.FE.Hardness
