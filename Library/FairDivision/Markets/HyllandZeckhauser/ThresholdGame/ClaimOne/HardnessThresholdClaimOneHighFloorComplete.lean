import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimOne.HardnessThresholdClaimOneHighRevenueCap
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoParameterWindow
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdFloorClaimOneLower

/-!
# Claim 1 high-price floor from actual restricted-HZ market rows

Under the manuscript's quadratic accuracy scale, a high-price deficit of
`64 k ε` makes each of the two half-value alternatives cost upper buyers
at most one hundred. Their approved spending is at least nine tenths of
their population budgets, while unit column supply caps high revenue at
`32P`. The corrected two-alternative crowding contradiction gives the
high-price floor. The middle lower bound is the separately staged floor-row
Claim 1 theorem and is kept explicit here.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Actual high-group price lies within `O(kε)` below twice the floor
reference price. All spending and high-revenue bounds are derived from
restricted HZ, common optimal duality, and the named market roles. -/
theorem upperBuyerFin_highPrice_ge_twiceFloor_sub_scaleError
    (hG : G.IsAdmissible) (v : Fin n)
    (e ε rF rU m P : ℝ)
    (he : e ≤ 1) (hε : 0 < ε)
    (haccuracy : ε ≤ e / (12 * (s.k : ℝ)) ^ 2)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceF : ∀ g ∈ s.goodSetFin G hG
      (s.floorReferenceGoodSet G v), p g = rF)
    (hpriceU : ∀ g ∈ s.goodSetFin G hG
      (s.upperReferenceGoodSet G v), p g = rU)
    (hpriceM : ∀ g ∈ s.goodSetFin G hG
      (s.middleGoodSet G v), p g = m)
    (hpriceH : ∀ g ∈ s.goodSetFin G hG
      (s.highGoodSet G v), p g = P)
    (hm : rF - 64 * ε ≤ m) :
    2 * rF - 64 * (s.k : ℝ) * ε ≤ P := by
  classical
  have hkNat : 28032 ≤ s.k := s.k_lower
  have hk : (28032 : ℝ) ≤ (s.k : ℝ) := by exact_mod_cast hkNat
  have hε0 : 0 ≤ ε := le_of_lt hε
  have hsmall := s.scale_mul_error_le_oneTenThousand_of_source_accuracy
    e ε he hε0 haccuracy
  have hεhi : ε ≤ 1 / 100 := by nlinarith [hsmall]
  have hrF := (s.floorReferencePrice_window_of_uniform
    G hG v ε rF hε0 hεhi x p hHZ hpriceF).2
  have hrU := le_of_lt (s.floorReferencePrice_lt_upperReferencePrice_of_source_accuracy
    G hG v e ε rF rU he hε0 haccuracy x p hHZ hpriceF hpriceU)
  obtain ⟨β, μ, hdual⟩ :=
    s.exists_upperBuyerFin_commonDemandDual G hG v ε x p hHZ
  have hμ := s.upperBuyerCommonDual_mu_zero_of_referenceFloors
    G hG v ε rF rU β μ hε0 hεhi x p hHZ hpriceF hpriceU hdual
  have hH : (s.goodSetFin G hG (s.highGoodSet G v)).Nonempty := by
    apply Finset.card_pos.mp
    rw [s.goodSetFin_card G hG, s.highGoodSet_card G v]
    change (0 : ℕ) < 32
    decide
  obtain ⟨gH, hgH⟩ := hH
  let Δ : ℝ := 64 * (s.k : ℝ) * ε
  have hΔpos : 0 < Δ := by dsimp [Δ]; positivity
  have hΔscale : 256 * ε ≤ Δ := by
    have hstep : 0 ≤ ((s.k : ℝ) - 4) * ε :=
      mul_nonneg (by linarith) hε0
    dsimp [Δ]
    nlinarith
  have hdeg : (G.outNeighbors v).card ≤ 2 := (hG.2.2 v).2
  have hprod := Nat.mul_le_mul_left (4 * s.k) hdeg
  have hcard : (s.buyerSetFin G (s.upperBuyerSet G v)).card ≤
      8 * s.k := by
    rw [s.buyerSetFin_card G, s.upperBuyerSet_card G v]
    unfold upperBuyers
    omega
  have hcardR :
      ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) ≤
        8 * (s.k : ℝ) := by exact_mod_cast hcard
  have hcardMul := mul_le_mul_of_nonneg_right hcardR hε0
  have hcardEq : (s.buyerSetFin G (s.upperBuyerSet G v)).card =
      s.upperBuyers (G.outNeighbors v).card := by
    rw [s.buyerSetFin_card G, s.upperBuyerSet_card G v]
  have hcardEqR :
      ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) =
      (s.upperBuyers (G.outNeighbors v).card : ℝ) := by
    exact_mod_cast hcardEq
  have hCε : (s.upperBuyers (G.outNeighbors v).card : ℝ) * ε ≤ 1 := by
    rw [← hcardEqR]
    set_option maxRecDepth 4096 in
      nlinarith [hcardMul, hsmall]
  have hCεΔ :
      (s.upperBuyers (G.outNeighbors v).card : ℝ) * ε ≤ Δ / 4 := by
    rw [← hcardEqR]
    dsimp [Δ]
    set_option maxRecDepth 4096 in
      nlinarith [hcardMul]
  have hmiddleCap (hdeficit : P < 2 * rF - Δ) :
      (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
          p g * x i g) ≤ 100 := by
    have hraw := s.upperBuyerFin_middleExpenditure_le_hundred
      G hG v gH hgH ε rF m P β μ Δ hε0 hrF hm
      (le_of_lt hdeficit) hΔscale hΔpos x p hHZ
      (hpriceH gH hgH) hpriceM hdual hμ hCε hCεΔ
    simpa only [mul_comm] using hraw
  have hreferenceCap (hdeficit : P < 2 * rF - Δ) :
      (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.upperReferenceGoodSet G v),
          p g * x i g) ≤ 100 := by
    have hraw := s.upperBuyerFin_referenceExpenditure_le_hundred
      G hG v gH hgH ε rF rU P β μ Δ hε0 hrF hrU
      (le_of_lt hdeficit) hΔpos x p hHZ
      (hpriceH gH hgH) hpriceU hdual hμ hCε hCεΔ
    simpa only [mul_comm] using hraw
  have hhighRevenue := s.upperBuyerFin_highExpenditure_le_thirtyTwoPrice
    G hG v ε P x p hHZ hpriceH
  have hfloor := s.upperBuyerFin_highPrice_ge_floorReference_of_threeGroupCaps
    G hG v ε rF rU P Δ hε0 hεhi hrF (le_of_lt hΔpos)
    x p hHZ hpriceF hpriceU hhighRevenue hmiddleCap hreferenceCap
  simpa only [Δ] using hfloor

end ThresholdMarketScale
end FairDivision.FE.Hardness
