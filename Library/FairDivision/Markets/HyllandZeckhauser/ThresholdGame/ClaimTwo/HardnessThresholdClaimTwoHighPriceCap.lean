import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZClaimTwoHighPriceCap
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdUpperApprovedSpendingComplete
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdFloorReferenceWindow

/-!
# Actual-market Claim 2 high-price cap

The high-good payment lower bound supplies the high-option slack estimate.
The common upper-buyer dual, with zero mass multiplier, supplies reference
feasibility. This converts Claim 2's first revenue comparison into a bound
on the actual high-group price.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The actual upper-reference group has the sharper `21/10` price cap
needed to absorb the high price appearing in its own slack error. -/
theorem upperReferencePrice_le_twentyOneTenths
    (hG : G.IsAdmissible) (v : Fin n)
    (ε r : ℝ) (hε : 0 ≤ ε) (hεhi : ε ≤ 1 / 100)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hprice : ∀ g ∈ s.goodSetFin G hG
      (s.upperReferenceGoodSet G v), p g = r) :
    r ≤ 21 / 10 := by
  have hUq : s.upperEndpoint ≤ 4 := by
    unfold upperEndpoint
    have hk : (0 : ℚ) < s.k := by exact_mod_cast
      (lt_of_lt_of_le (by decide : 0 < 28032) s.k_lower)
    have hfrac : (0 : ℚ) ≤ 1 / (4 * (s.k : ℚ)) := by positivity
    linarith
  have hU : (s.upperEndpoint : ℝ) ≤ 4 := by exact_mod_cast hUq
  have hηq := (s.floor_referenceTolerance_window).2
  have hη : (s.referenceTolerance : ℝ) ≤ 1 / 10 := by
    have hcast := (Rat.cast_le (K := ℝ)).2 hηq
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hcast
  have hsum : (s.upperEndpoint : ℝ) +
      (s.referenceTolerance : ℝ) ≤ 41 / 10 := by linarith
  have hsum0 : 0 ≤ (s.upperEndpoint : ℝ) +
      (s.referenceTolerance : ℝ) := by
    have hUpos : (0 : ℚ) < s.upperEndpoint := by
      unfold upperEndpoint
      have hk : (8 : ℚ) ≤ s.k := by exact_mod_cast
        (show 8 ≤ s.k from (by decide : 8 ≤ 28032).trans s.k_lower)
      have hk0 : (0 : ℚ) < s.k := by linarith
      have hfrac : 1 / (4 * (s.k : ℚ)) ≤ 1 := by
        apply (div_le_iff₀ (by positivity)).2
        nlinarith
      linarith
    have hηnonneg := (s.floor_referenceTolerance_window).1
    exact_mod_cast add_nonneg (le_of_lt hUpos) hηnonneg
  have hprod : ((s.upperEndpoint : ℝ) +
      (s.referenceTolerance : ℝ)) * ε ≤ 41 / 1000 := by
    have h := mul_le_mul_of_nonneg_right hsum hε
    nlinarith
  have hcap := s.upperReferencePrice_nominalUpper_of_uniform
    G hG v ε r hε x p hHZ hprice
  nlinarith [hsum, hprod, hcap]

/-- The named upper-buyer middle option supplies the easy half of
Claim 2's middle-price comparison after the high price is capped. -/
theorem upperBuyerFin_middlePrice_lower_of_highSlack
    (hG : G.IsAdmissible) (v : Fin n)
    (i gM : Fin (s.marketSize G))
    (hi : i ∈ s.buyerSetFin G (s.upperBuyerSet G v))
    (hgM : gM ∈ s.goodSetFin G hG (s.middleGoodSet G v))
    (p : Fin (s.marketSize G) → ℝ)
    (P m β μ E : ℝ)
    (hP : 0 ≤ P) (hPfive : P ≤ 5) (hE : 0 ≤ E)
    (hμ : μ = 0) (hpriceM : p gM = m)
    (hdual : IsHZDemandDualOptimal
      (s.marketValueFin G hG i) p β μ)
    (hhigh : β * P + μ - 1 ≤ E) :
    P / 2 - (5 / 2) * E ≤ m := by
  have hmiddle := hdual.2.2.2.1 gM
  rw [s.upperBuyerFin_middleValue G hG v i gM hi hgM,
    hpriceM, hμ] at hmiddle
  have hβ := hdual.1
  have hm : 0 ≤ m := by
    by_contra hn
    have hmneg : m < 0 := lt_of_not_ge hn
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos hβ (le_of_lt hmneg)
    linarith
  rw [hμ] at hhigh
  simp only [add_zero] at hmiddle hhigh
  exact hzMiddlePrice_lower_of_highOption
    P m β E hP hPfive hm hE hmiddle hhigh

/-- At the actual upper-buyer role fiber, positive high payment and
reference-option feasibility imply the quantitative Claim 2 high cap.
The population-smallness premise is the paper's `Kε` hierarchy. -/
theorem upperBuyerFin_highPrice_cap_of_positivePayment
    (hG : G.IsAdmissible) (v : Fin n)
    (ε P rU β μ : ℝ)
    (hε : 0 ≤ ε) (hεhi : ε ≤ 1 / 100)
    (hP : 0 ≤ P) (hμ : μ = 0)
    (hsmall : ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) * ε ≤ 1 / 200)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceH : ∀ g ∈ s.goodSetFin G hG
      (s.highGoodSet G v), p g = P)
    (hpriceR : ∀ g ∈ s.goodSetFin G hG
      (s.upperReferenceGoodSet G v), p g = rU)
    (hdual : ∀ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p β μ)
    (hpositive : 1 / 2 ≤
      ∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.highGoodSet G v),
          p g * x i g) :
    P ≤ 5 ∧
      P ≤ ((s.upperEndpoint : ℚ) : ℝ) +
        ((s.referenceTolerance : ℚ) : ℝ) +
        (((s.upperEndpoint : ℚ) : ℝ) +
          ((s.referenceTolerance : ℚ) : ℝ)) * ε +
        84 * (((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) * ε) := by
  classical
  let I := s.buyerSetFin G (s.upperBuyerSet G v)
  let R := s.goodSetFin G hG (s.upperReferenceGoodSet G v)
  have hI : I.Nonempty := by
    apply Finset.card_pos.mp
    dsimp [I]
    rw [s.buyerSetFin_card G, s.upperBuyerSet_card G v]
    have hC := s.upperBuyerPopulation_ge_thousand G hG v
    omega
  have hR : R.Nonempty := by
    apply Finset.card_pos.mp
    dsimp [R]
    rw [s.goodSetFin_card G hG]
    exact Finset.card_pos.mpr (s.upperReferenceGoodSet_nonempty G v)
  obtain ⟨i, hi⟩ := hI
  obtain ⟨g, hg⟩ := hR
  have hβr : (1 / 2 : ℝ) ≤ β * rU := by
    have hg' := (hdual i hi).2.2.2.1 g
    rw [s.upperBuyerFin_referenceValue G hG v i g hi hg,
      hpriceR g hg, hμ] at hg'
    linarith
  have hr0 : 0 ≤ rU := by
    have hβ := (hdual i hi).1
    by_contra hn
    have hrneg : rU < 0 := lt_of_not_ge hn
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos hβ (le_of_lt hrneg)
    linarith
  have hslack := s.upperBuyer_highOptionSlack_le_of_positivePayment
    G hG v ε P β μ hε hP x p hHZ hpriceH hdual hpositive
  rw [hμ] at hslack
  let t : ℝ := (I.card : ℝ) * ε
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hthi : t ≤ 1 / 200 := by simpa only [t, I] using hsmall
  have hbasic : P ≤ 2 * rU * (1 + 4 * t * P) := by
    apply hzHighPrice_le_twiceReference_mul_error P rU β (4 * t * P)
      hP hr0 hβr
    dsimp [t, I]
    nlinarith [hslack]
  have hrhi := s.upperReferencePrice_le_twentyOneTenths
    G hG v ε rU hε hεhi x p hHZ hpriceR
  have hfive := hzHighPrice_le_five_of_reference_window
    P rU t hP hr0 hrhi ht hthi hbasic
  have hadd := hzHighPrice_le_twiceReference_add_error
    P rU t hP hr0 hrhi ht hthi hbasic
  have href := s.upperReferencePrice_nominalUpper_of_uniform
    G hG v ε rU hε x p hHZ hpriceR
  constructor
  · exact hfive
  · dsimp [t, I] at hadd
    nlinarith [hadd, href]

end ThresholdMarketScale
end FairDivision.FE.Hardness
