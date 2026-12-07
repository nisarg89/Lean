import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Decoding.HardnessThresholdOffsetWordReduction
import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZPriceWordProjection

/-!
# Price-only implementation of the deterministic threshold answer map

The mathematical reduction parses a full restricted-HZ witness. This module
factors its answer map through a streaming parser that discards allocation
values after validating their encoding. The equality is for every Boolean
word, so it includes malformed inputs.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The answer map evaluated from the price-only HZ stream. -/
def thresholdAnswerWordOfHZPriceStreamOffset
    (hG : G.IsAdmissible) (hzAnswerWord : List Bool) :
    Option (List Bool) := do
  let p ← decodeHZPricesOnly (s.marketSize G) hzAnswerWord
  pure (thresholdAnswerBits (s.decodeThresholdOffsetRat G hG p))

/-- Price-only parsing implements the exact all-answer reduction map. -/
theorem thresholdAnswerWordOfHZPriceStreamOffset_eq
    (hG : G.IsAdmissible) (hzAnswerWord : List Bool) :
    s.thresholdAnswerWordOfHZPriceStreamOffset G hG hzAnswerWord =
      s.thresholdAnswerWordOfHZOffset G hG hzAnswerWord := by
  unfold thresholdAnswerWordOfHZPriceStreamOffset
    thresholdAnswerWordOfHZOffset
  rw [decodeHZPricesOnly_eq]
  cases h : decodeHZGridWitnessRational
      (s.marketSize G) hzAnswerWord with
  | none => simp [h]
  | some pair =>
      rcases pair with ⟨x, p⟩
      simp [h]

/-- Every accepted HZ word is decoded through the price-only stream to
the threshold solution supplied by the manuscript's local implication. -/
theorem thresholdAnswerWordOfHZPriceStreamOffset_sound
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
      s.thresholdAnswerWordOfHZPriceStreamOffset G hG hzAnswerWord =
        some thresholdAnswerWord ∧
      thresholdWordRelation (thresholdGraphBits G)
        thresholdAnswerWord := by
  rw [s.thresholdAnswerWordOfHZPriceStreamOffset_eq G hG]
  exact s.thresholdAnswerWordOfHZOffset_sound
    G hG ζ hzAnswerWord hanswer hlocal

end ThresholdMarketScale
end FairDivision.FE.Hardness
