import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoLowUpper
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoLowerDearDual

/-!
# Upper low/middle comparison with its lower-link dual constructed

The strict dear-low branch itself determines the common optimal lower
link dual `(1/m,0)`. This removes the external lower-dual premise from
the market-clearing price comparison.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

theorem lowPrice_le_halfMiddle_add_comparisonTolerance_of_HZ
    (hG : G.IsAdmissible) (v : Fin n)
    (gM gR : Fin (s.marketSize G))
    (hgM : gM ∈ s.goodSetFin G hG (s.middleGoodSet G v))
    (hgR : gR ∈ s.goodSetFin G hG (s.floorReferenceGoodSet G v))
    (ε q m rF eWindow βF μF : ℝ)
    (hε : 0 ≤ ε)
    (hscaled : (s.k : ℝ) * ε ≤ 1 / 1000000)
    (hq : 0 < q) (hm1 : 1 ≤ m) (hm3 : m ≤ 3)
    (hmFloor : rF - eWindow ≤ m)
    (hWindow : eWindow ≤
      ((s.referenceTolerance : ℚ) : ℝ) + 25000 * (s.k : ℝ) * ε)
    (hβF : 1 / 4 ≤ βF)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceL : ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G v),
      p g = q)
    (hpriceM : ∀ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
      p g = m)
    (hpriceR : ∀ g ∈ s.goodSetFin G hG
      (s.floorReferenceGoodSet G v), p g = rF)
    (hdualF : ∀ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p βF μF) :
    q ≤ m / 2 +
      (((s.referenceTolerance : ℚ) : ℝ) +
        25000 * (s.k : ℝ) * ε) := by
  let η : ℝ := ((s.referenceTolerance : ℚ) : ℝ) +
    25000 * (s.k : ℝ) * ε
  by_cases hgoal : q ≤ m / 2 + η
  · exact hgoal
  have hη : 0 < η := s.comparisonTolerance_pos ε hε
  have hdear : m / 2 ≤ q := by linarith
  obtain ⟨hβL, hdualL⟩ := s.lowerBuyerFin_commonDearLowDual
    G hG v gM hgM ε q m hm1 hm3 hdear x p hHZ hpriceL hpriceM
  exact s.lowPrice_le_halfMiddle_add_comparisonTolerance
    G hG v gM gR hgM hgR ε q m rF eWindow (1 / m) 0 βF μF
    hε hscaled hq hmFloor hWindow hβL hβF
    x p hHZ hpriceL hpriceM hpriceR hdualL hdualF

end ThresholdMarketScale
end FairDivision.FE.Hardness
