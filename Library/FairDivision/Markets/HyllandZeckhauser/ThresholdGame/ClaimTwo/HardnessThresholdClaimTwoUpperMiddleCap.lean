import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoMiddleClearing
import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZClaimTwoMiddleRevenue
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdUpperCommonDual
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZUnboundedOptionPopulation

/-!
# Claim 2: actual upper-buyer middle expenditure under a strict price gap

The high option of a named upper buyer has utility one, while each local
middle good has utility one half.  A common optimal demand dual with zero
mass multiplier therefore gives a reduced-slack gap of at least
`β (m-P/2)`.  Restricted-HZ complementary slackness and the manuscript's
`Cε` hierarchy bound this population's actual middle expenditure by one.
The zero mass multiplier and the high-price upper window come from Claim 1;
they are explicit inputs rather than consequences of the strict gap.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The named upper population's middle payment is at most one when
`m-P/2` exceeds the aggregate HZ error.  The price `m` need not have an
independent upper bound: `m=P/2+Δ` and `P≤21/5` give the bound used in the
scalar expenditure lemma. -/
theorem upperBuyer_middleExpenditure_le_one_of_gap
    (hG : G.IsAdmissible) (v : Fin n)
    (ε P m β μ Δ : ℝ)
    (hε : 0 ≤ ε) (hPmax : P ≤ 21 / 5)
    (hΔ : Δ = m - P / 2) (hΔpos : 0 < Δ)
    (hμ : μ = 0)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceH : ∀ g ∈ s.goodSetFin G hG (s.highGoodSet G v),
      p g = P)
    (hpriceM : ∀ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
      p g = m)
    (hdual : ∀ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p β μ)
    (hCε : ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) * ε ≤ 1 / 100)
    (hgap : 100 *
      (((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) * ε) ≤ Δ) :
    (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
      ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
        x i g * p g) ≤ 1 := by
  classical
  let I := s.buyerSetFin G (s.upperBuyerSet G v)
  let M := s.goodSetFin G hG (s.middleGoodSet G v)
  let E : ℝ := ∑ i ∈ I, ∑ g ∈ M, x i g * p g
  let t : ℝ := (I.card : ℝ) * ε
  let σ : ℝ := hzOptionSlack β μ m (1 / 2)
  have hI : I.Nonempty := by
    apply Finset.card_pos.mp
    dsimp [I]
    rw [s.buyerSetFin_card G, s.upperBuyerSet_card G v]
    have hpop := s.upperBuyerPopulation_ge_thousand G hG v
    omega
  obtain ⟨i₀, hi₀⟩ := hI
  have hH : (s.goodSetFin G hG (s.highGoodSet G v)).Nonempty := by
    apply Finset.card_pos.mp
    rw [s.goodSetFin_card G hG, s.highGoodSet_card G v]
    norm_num [highGoods]
  obtain ⟨gH, hgH⟩ := hH
  have hβ0 : 0 ≤ β := (hdual i₀ hi₀).1
  have hhigh : 0 ≤ hzOptionSlack β μ P 1 := by
    have hfeasible := (hdual i₀ hi₀).2.2.2.1 gH
    rw [s.upperBuyerFin_highValue G hG v i₀ gH hi₀ hgH,
      hpriceH gH hgH] at hfeasible
    simpa only [hzOptionSlack] using sub_nonneg.mpr hfeasible
  have hβ : 1 / 5 ≤ β := by
    apply hzUpperBeta_ge_fifth_of_zeroMassMultiplier P β hPmax hβ0
    simpa only [hμ] using hhigh
  have hP0 : 0 ≤ P := by
    have hpg := hHZ.2.1 gH
    rw [hpriceH gH hgH] at hpg
    exact hpg
  have hm0 : 0 ≤ m := by nlinarith
  have hσgap : β * Δ ≤ σ := by
    dsimp [σ]
    rw [hzUpperMiddleSlack_identity (1 / 2) m P β μ]
    have hμ0 : 0 ≤ μ := by rw [hμ]
    nlinarith [mul_nonneg hβ0 (le_of_lt hΔpos), hhigh]
  have hσ0 : 0 ≤ σ := by nlinarith [mul_nonneg hβ0 (le_of_lt hΔpos)]
  have hslack : ∀ i ∈ I, ∀ g ∈ M,
      σ ≤ β * p g + μ - s.marketValueFin G hG i g := by
    intro i hi g hg
    dsimp [σ, hzOptionSlack]
    rw [hpriceM g hg,
      s.upperBuyerFin_middleValue G hG v i g hi hg]
  have hcharge := hzPopulationExpenditure_mul_slack_le_twoError_mul_price
    ε σ m hε hσ0 hm0 (s.marketValueFin G hG) x p hHZ
    I M β μ hdual hslack
    (fun g hg => le_of_eq (hpriceM g hg))
  have hE0 : 0 ≤ E := by
    dsimp [E]
    apply Finset.sum_nonneg
    intro i hi
    apply Finset.sum_nonneg
    intro g hg
    exact mul_nonneg (hHZ.1.1 i g) (hHZ.2.1 g)
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have htsmall : t ≤ 1 / 100 := by simpa only [t, I] using hCε
  have hgap' : 100 * t ≤ Δ := by simpa only [t, I] using hgap
  have hmupper : m ≤ 5 / 2 + Δ := by linarith
  have hcharge' : σ * E ≤ 2 * t * m := by
    dsimp [E, t]
    calc
      σ * (∑ i ∈ I, ∑ g ∈ M, x i g * p g) ≤
          ((2 * ε) * m) * (I.card : ℝ) := hcharge
      _ = 2 * ((I.card : ℝ) * ε) * m := by ring
  exact hzMiddleExpenditure_le_one_of_slack_gap m β σ E Δ t
    hβ hΔpos hσgap hE0 hmupper ht0 htsmall hgap' hcharge'

end ThresholdMarketScale
end FairDivision.FE.Hardness
