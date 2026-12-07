import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Decoding.HardnessThresholdOffsetPriceDecoder
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Decoding.HardnessThresholdWordReductionSemantic

/-!
# Threshold-word reduction using deterministic market indices

The HZ instance is serialized from the prefix-block buyer and good roles.
The answer decoder first pulls prices back to the manuscript's semantic good
indices, then applies its group-minimum price formula.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Price-only answer map for the explicit prefix-block market. -/
def thresholdAnswerWordOfHZOffset (hG : G.IsAdmissible)
    (hzAnswerWord : List Bool) : Option (List Bool) :=
  match decodeHZGridWitnessRational (s.marketSize G) hzAnswerWord with
  | none => none
  | some (_, p) =>
      some (thresholdAnswerBits
        (s.decodeThresholdOffsetRat G hG p))

/-- Every accepted rational HZ answer to the deterministically numbered
market decodes to a solution of the threshold graph, provided the local
market-price implication theorem holds for semantic markets. -/
theorem thresholdAnswerWordOfHZOffset_sound
    (hG : G.IsAdmissible) (ζ : ℚ)
    (hzAnswerWord : List Bool)
    (hanswer : IsRestrictedHZAnswerWordFor ζ
      (s.marketValueFinOffset G hG) hzAnswerWord)
    (hlocal : ∀ (x : Fin (s.marketSize G) →
        Fin (s.marketSize G) → ℚ)
      (p : Fin (s.marketSize G) → ℚ),
      IsRestrictedApproxHZRational (ζ : ℝ)
        (s.marketValueFin G hG) x p →
      ∀ v : Fin n,
        s.LocalThresholdImplications G hG
          (thresholdTolerance : ℝ) (fun g => (p g : ℝ)) v) :
    ∃ thresholdAnswerWord : List Bool,
      s.thresholdAnswerWordOfHZOffset G hG hzAnswerWord =
        some thresholdAnswerWord ∧
      thresholdWordRelation (thresholdGraphBits G)
        thresholdAnswerWord := by
  obtain ⟨x, p, hdecode, hHZ⟩ := hanswer
  let xOld : Fin (s.marketSize G) →
      Fin (s.marketSize G) → ℚ :=
    fun i g => x ((s.buyerOffsetPermutation G) i)
      ((s.goodOffsetPermutation G hG) g)
  let pOld : Fin (s.marketSize G) → ℚ :=
    fun g => p ((s.goodOffsetPermutation G hG) g)
  have hOld : IsRestrictedApproxHZRational (ζ : ℝ)
      (s.marketValueFin G hG) xOld pOld := by
    exact s.restrictedApproxHZRational_offset_to_semantic
      G hG (ζ : ℝ) x p hHZ
  let z : Fin n → ℚ := s.decodeThresholdRat G hG pOld
  have hz : G.IsRationalThresholdSolution thresholdTolerance z := by
    exact s.rationalThresholdSolution_of_localImplications G hG
      thresholdTolerance pOld (hlocal xOld pOld hOld)
  have hzEq : s.decodeThresholdOffsetRat G hG p = z := by
    funext v
    exact s.decodeThresholdOffsetRat_eq_semantic G hG p v
  refine ⟨thresholdAnswerBits z, ?_, ?_⟩
  · simp [thresholdAnswerWordOfHZOffset, hdecode, hzEq]
  · exact thresholdWordRelation_of_rational_solution G z hG hz

/-- The deterministic valuation word belongs to the HZ source promise. -/
theorem thresholdMarketWordOffset_sourcePromise
    (hG : G.IsAdmissible) :
    ∃ u : Fin (s.marketSize G) →
      Fin (s.marketSize G) → ℚ,
      FairDivision.FE.decodeRationalInstancePrefix
        (FairDivision.FE.rationalInstanceBits u) =
          some ⟨s.marketSize G, s.marketSize G, (u, [])⟩ ∧
      RestrictedHZThreeValuePromise u := by
  refine ⟨s.marketValueFinOffset G hG, ?_,
    s.marketValueFinOffset_sourcePromise G hG⟩
  simpa using
    (FairDivision.FE.decodeRationalInstancePrefix_append
      (s.marketValueFinOffset G hG) [])

/-- All-answer soundness of the canonical deterministic market word. -/
theorem thresholdMarketWordOffset_allAnswersSound
    (hG : G.IsAdmissible) (ζ : ℚ)
    (hzAnswerWord : List Bool)
    (haccepted : restrictedHZThreeValueWordRelation ζ
      (FairDivision.FE.rationalInstanceBits
        (s.marketValueFinOffset G hG)) hzAnswerWord)
    (hlocal : ∀ (x : Fin (s.marketSize G) →
        Fin (s.marketSize G) → ℚ)
      (p : Fin (s.marketSize G) → ℚ),
      IsRestrictedApproxHZRational (ζ : ℝ)
        (s.marketValueFin G hG) x p →
      ∀ v : Fin n,
        s.LocalThresholdImplications G hG
          (thresholdTolerance : ℝ) (fun g => (p g : ℝ)) v) :
    ∃ thresholdAnswerWord : List Bool,
      s.thresholdAnswerWordOfHZOffset G hG hzAnswerWord =
        some thresholdAnswerWord ∧
      thresholdWordRelation (thresholdGraphBits G)
        thresholdAnswerWord := by
  obtain ⟨x, p, hdecode, hHZ⟩ :=
    restrictedHZThreeValueWordRelation_answer_of_canonical ζ
      (s.marketValueFinOffset G hG) hzAnswerWord haccepted
  exact s.thresholdAnswerWordOfHZOffset_sound G hG ζ hzAnswerWord
    ⟨x, p, hdecode, hHZ⟩ hlocal

end ThresholdMarketScale
end FairDivision.FE.Hardness
