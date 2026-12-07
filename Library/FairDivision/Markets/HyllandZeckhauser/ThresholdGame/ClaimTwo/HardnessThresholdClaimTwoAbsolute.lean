import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoMiddleLower
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoMiddleUpper
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoLowUpper
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoLowLower

/-!
# Absolute price comparisons in Claim 2

The four named market contradictions and dual estimates have directional
conclusions. The manuscript states their result as two absolute errors;
this small final lemma performs exactly that conversion.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

/-- Assemble the two absolute Claim 2 comparisons from their four
market-derived directional bounds. -/
theorem claimTwo_absolutePriceComparisons
    (s : ThresholdMarketScale) (ε q m P : ℝ)
    (hMiddleLower : P / 2 -
      (((s.referenceTolerance : ℚ) : ℝ) +
        25000 * (s.k : ℝ) * ε) ≤ m)
    (hMiddleUpper : m ≤ P / 2 +
      (((s.referenceTolerance : ℚ) : ℝ) +
        25000 * (s.k : ℝ) * ε))
    (hLowLower : m / 2 -
      (((s.referenceTolerance : ℚ) : ℝ) +
        25000 * (s.k : ℝ) * ε) ≤ q)
    (hLowUpper : q ≤ m / 2 +
      (((s.referenceTolerance : ℚ) : ℝ) +
        25000 * (s.k : ℝ) * ε)) :
    |m - P / 2| ≤
        (((s.referenceTolerance : ℚ) : ℝ) +
          25000 * (s.k : ℝ) * ε) ∧
      |q - m / 2| ≤
        (((s.referenceTolerance : ℚ) : ℝ) +
          25000 * (s.k : ℝ) * ε) := by
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

end ThresholdMarketScale
end FairDivision.FE.Hardness
