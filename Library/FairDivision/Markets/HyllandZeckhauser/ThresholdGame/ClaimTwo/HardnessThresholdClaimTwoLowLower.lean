import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoCheapLowClearing
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoFloorMiddleGap
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoLowerMixedDual
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoMarketBudgets

/-!
# Opposite low/middle price comparison from mixed demand

The cheap-low branch uses the exact two-good mixed lower-link demand,
its positive mass multiplier, the direct Claim 1 low/reference lower
bound, and middle-good revenue. The floor middle cap follows from the
reference gap made by a cheap low price. Both exceptional populations
spend at most one, leaving too little money to clear the middle supply.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The manuscript's opposite strict direction is impossible under its
Claim 1 windows and the literal restricted-HZ market. The already
established middle/high comparison is used only through the middle
revenue floor, and the preceding cheap-low direction supplies `q<1`. -/
theorem lowPrice_ge_halfMiddle_sub_comparisonTolerance
    (hG : G.IsAdmissible) (v : Fin n)
    (gL gM : Fin (s.marketSize G))
    (hgL : gL ∈ s.goodSetFin G hG (s.lowGoodSet G v))
    (hgM : gM ∈ s.goodSetFin G hG (s.middleGoodSet G v))
    (ε q m rF βF μF : ℝ)
    (hε : 0 ≤ ε)
    (hscaled : (s.k : ℝ) * ε ≤ 1 / 1000000)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hqhi : q ≤ 11 / 10)
    (hqlower : 1 - 3 / (16 * (s.k : ℝ)) - 59 * ε ≤ q)
    (hqFloor : rF / 2 - 56 * ε ≤ q)
    (hm1 : 1 < m) (hm3 : m ≤ 3)
    (hmFloor : 2 - 1 / (2 * (s.k : ℝ)) ≤ m)
    (hrFhi : rF ≤ 21 / 10)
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
    m / 2 -
      (((s.referenceTolerance : ℚ) : ℝ) +
        25000 * (s.k : ℝ) * ε) ≤ q := by
  let η : ℝ := ((s.referenceTolerance : ℚ) : ℝ) +
    25000 * (s.k : ℝ) * ε
  have hη : 0 < η := s.comparisonTolerance_pos ε hε
  have hbudget := s.comparisonTolerance_populationBudgets
    G hG v ε hε hscaled
  by_contra hnot
  have hstrict : q < m / 2 - η := lt_of_not_ge hnot
  let Δ : ℝ := m / 2 - q
  have hΔ : 0 < Δ := by dsimp [Δ]; linarith
  have hgapCmp : η ≤ Δ := by dsimp [Δ]; linarith
  have hcheap : q < m / 2 := by linarith
  have hD : 0 < m - q := by linarith
  have hDhi : m - q ≤ 3 := by linarith
  let β : ℝ := 1 / (2 * (m - q))
  let μ : ℝ := (m - 2 * q) / (2 * (m - q))
  have hμD : μ * (m - q) = Δ := by
    simpa only [μ, Δ] using
      hzLowerMixedDual_mass_gap_identity q m hD
  have hdualL : ∀ i ∈ s.buyerSetFin G (s.lowerBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p β μ := by
    simpa only [β, μ] using s.lowerBuyerFin_commonMixedDual
      G hG v gL gM hgL hgM q m hq0 hq1 hm1 hcheap p hHZ.2.1
      hpriceL hpriceM
  have hlower := s.lowerBuyerFin_middleExpenditure_le_one_of_cheapLow
    G hG v ε q m Δ β μ hε hΔ hscaled hgapCmp
    hq0 hqhi hqlower (le_of_lt hcheap) hD hDhi hμD
    x p hHZ hpriceL hpriceM hdualL
  have hk : (1 : ℝ) ≤ (s.k : ℝ) := by
    exact_mod_cast (show 1 ≤ s.k from
      (by decide : 1 ≤ 28032).trans s.k_lower)
  have href : (0 : ℝ) ≤ ((s.referenceTolerance : ℚ) : ℝ) := by
    exact_mod_cast (s.floor_referenceTolerance_window).1
  have hεk : ε ≤ (s.k : ℝ) * ε := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) hε]
  have hηlarge : 112 * ε ≤ η := by
    dsimp [η]
    nlinarith [hεk, href]
  let Γ : ℝ := m - rF
  have hΓge : η ≤ Γ := by
    dsimp [Γ]
    nlinarith [hstrict, hqFloor, hηlarge]
  have hΓpos : 0 < Γ := lt_of_lt_of_le hη hΓge
  have hfloorX := s.floorBuyer_middleExpenditure_le_one_of_referenceGap
    G hG v ε m rF βF μF Γ hε hrFhi rfl hΓpos hβF
    x p hHZ hpriceR hpriceM hdualF
    hbudget.2.2.1 (by linarith [hbudget.2.2.2.1])
  have hfloor :
      (∑ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
          p g * x i g) ≤ 1 := by
    calc
      (∑ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
          p g * x i g) =
          (∑ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
            ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
              x i g * p g) := by
                apply Finset.sum_congr rfl
                intro i _
                apply Finset.sum_congr rfl
                intro g _
                ring
      _ ≤ 1 := hfloorX
  have hsmallUpper :
      (s.upperBuyers (G.outNeighbors v).card : ℝ) * ε ≤ 1 := by
    have hcard :
        (s.buyerSetFin G (s.upperBuyerSet G v)).card =
          s.upperBuyers (G.outNeighbors v).card := by
      rw [s.buyerSetFin_card G, s.upperBuyerSet_card G v]
    rw [← hcard]
    linarith [hbudget.1]
  exact s.middleTarget_no_cheapLow_of_namedCaps
    G hG v ε m x p hHZ hpriceM hmFloor hlower hfloor hsmallUpper

end ThresholdMarketScale
end FairDivision.FE.Hardness
