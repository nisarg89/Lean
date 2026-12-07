import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoAbsolute
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoDerivedWindows
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoLowUpperClosed

/-!
# Local Claim 2 price chain in the named restricted HZ market

This theorem connects the four market-derived price comparisons in the
same order as the source proof. The only explicit inputs are Claim 1's
named price windows, high-group positive payment, and the common upper
and floor demand duals. The dear-low and cheap-low lower-link duals are
constructed within their respective comparison modules.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Claim 2's two absolute comparisons after Claim 1's named market
windows have been supplied. The parameter `e` is the source paper's
freely shrunk fixed accuracy coefficient. -/
theorem claimTwo_absolutePriceComparisons_of_marketWindows
    (hG : G.IsAdmissible) (v : Fin n)
    (iU gL gM gR : Fin (s.marketSize G))
    (hiU : iU ∈ s.buyerSetFin G (s.upperBuyerSet G v))
    (hgL : gL ∈ s.goodSetFin G hG (s.lowGoodSet G v))
    (hgM : gM ∈ s.goodSetFin G hG (s.middleGoodSet G v))
    (hgR : gR ∈ s.goodSetFin G hG
      (s.floorReferenceGoodSet G v))
    (e ε P m q rF βU μU βF μF : ℝ)
    (he : e ≤ 1 / 10000000) (hε : 0 ≤ ε)
    (haccuracy : ε ≤ e / (12 * (s.k : ℝ)) ^ 2)
    (hPmin : (7 / 2 : ℝ) ≤ P)
    (hPmax : P ≤ 21 / 5)
    (hPlo : ((s.lowerEndpoint : ℚ) : ℝ) -
      (((s.referenceTolerance : ℚ) : ℝ) +
        677 * (s.k : ℝ) * ε) ≤ P)
    (hPhi : P ≤ ((s.upperEndpoint : ℚ) : ℝ) +
      (((s.referenceTolerance : ℚ) : ℝ) +
        677 * (s.k : ℝ) * ε))
    (hPfloor : 2 * rF -
      (((s.referenceTolerance : ℚ) : ℝ) +
        677 * (s.k : ℝ) * ε) ≤ P)
    (hrFhi : rF ≤ 21 / 10)
    (hmFloor : rF - 64 * ε ≤ m)
    (hqFloor : rF / 2 - 56 * ε ≤ q)
    (hqhi : q ≤ 11 / 10)
    (hqlower : 1 - 3 / (16 * (s.k : ℝ)) - 59 * ε ≤ q)
    (hμU : μU = 0) (hβU : 1 / 5 ≤ βU)
    (hβF : 1 / 4 ≤ βF)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceH : ∀ g ∈ s.goodSetFin G hG (s.highGoodSet G v), p g = P)
    (hpriceM : ∀ g ∈ s.goodSetFin G hG (s.middleGoodSet G v), p g = m)
    (hpriceL : ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G v), p g = q)
    (hpriceR : ∀ g ∈ s.goodSetFin G hG
      (s.floorReferenceGoodSet G v), p g = rF)
    (hdualU : ∀ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p βU μU)
    (hdualF : ∀ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p βF μF)
    (hpositive : 1 / 2 ≤
      ∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.highGoodSet G v),
          p g * x i g) :
    let η : ℝ := ((s.referenceTolerance : ℚ) : ℝ) +
      25000 * (s.k : ℝ) * ε
    |m - P / 2| ≤ η ∧ |q - m / 2| ≤ η := by
  dsimp
  let ηWindow : ℝ := ((s.referenceTolerance : ℚ) : ℝ) +
    677 * (s.k : ℝ) * ε
  have hwindow : ηWindow ≤
      ((s.referenceTolerance : ℚ) : ℝ) +
        25000 * (s.k : ℝ) * ε :=
    s.effectiveWindowTolerance_le_comparisonTolerance ε hε
  have hscaled := s.scale_mul_error_le_oneMillion_of_source_accuracy
    e ε (by linarith : e ≤ 1) hε haccuracy
  have hP0 : 0 ≤ P := by linarith
  have hP5 : P ≤ 5 := by linarith
  have hMiddleLo :=
    s.upperBuyerFin_middlePrice_ge_halfHigh_sub_comparisonTolerance
      G hG v ε P m βU μU hε hP0 hP5 hμU hβU
      x p hHZ hpriceH hpriceM hdualU hpositive iU gM hiU hgM
  have hMiddleHi := s.middlePrice_le_halfHigh_add_comparisonTolerance
    G hG v ε P m rF ηWindow βU μU βF μF hε hscaled
    hPmax hrFhi hPlo hPfloor hwindow hμU hβF
    x p hHZ hpriceH hpriceM hpriceR hdualU hdualF
  have hMiddleWindows := s.middleWindows_of_claimTwo_comparisons
    e ε P m ηWindow he hε haccuracy hwindow hPlo hPhi
    hMiddleLo hMiddleHi
  have hk : (1 : ℝ) ≤ (s.k : ℝ) := by
    exact_mod_cast (show 1 ≤ s.k from
      (by decide : 1 ≤ 28032).trans s.k_lower)
  have hεk : ε ≤ (s.k : ℝ) * ε := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) hε]
  have hεtiny : ε ≤ 1 / 1000000 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) hε, hscaled]
  have hδhi := s.sourceDelta_le_oneThousandth
  have hqpos : 0 < q := by
    nlinarith [hqlower, hδhi, hεtiny]
  have href : (0 : ℝ) ≤ ((s.referenceTolerance : ℚ) : ℝ) := by
    exact_mod_cast (s.floor_referenceTolerance_window).1
  have hfloorError : 64 * ε ≤ ηWindow := by
    dsimp [ηWindow]
    nlinarith [hεk, href]
  have hMiddleFloor : rF - ηWindow ≤ m := by
    linarith [hmFloor, hfloorError]
  have hLowHi := s.lowPrice_le_halfMiddle_add_comparisonTolerance_of_HZ
    G hG v gM gR hgM hgR ε q m rF ηWindow βF μF
    hε hscaled hqpos (le_of_lt hMiddleWindows.2.1)
    hMiddleWindows.2.2 hMiddleFloor hwindow hβF
    x p hHZ hpriceL hpriceM hpriceR hdualF
  have hDerived := s.derivedWindows_of_claimTwo_upperComparisons
    e ε P m q ηWindow he hε haccuracy hwindow hPlo hPhi
    hMiddleLo hMiddleHi hLowHi
  have hLowLo := s.lowPrice_ge_halfMiddle_sub_comparisonTolerance
    G hG v gL gM hgL hgM ε q m rF βF μF hε hscaled
    (le_of_lt hqpos) hDerived.2.2.2 hqhi hqlower hqFloor
    hDerived.2.1 hDerived.2.2.1 hDerived.1 hrFhi hβF
    x p hHZ hpriceL hpriceM hpriceR hdualF
  exact s.claimTwo_absolutePriceComparisons ε q m P
    hMiddleLo hMiddleHi hLowLo hLowHi

end ThresholdMarketScale
end FairDivision.FE.Hardness
