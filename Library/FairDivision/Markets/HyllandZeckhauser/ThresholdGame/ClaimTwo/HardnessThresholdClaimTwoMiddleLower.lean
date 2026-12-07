import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoHighSlack
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoComparisonBudget
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdUpperTargetValue

/-!
# One direction of the Claim 2 middle versus high comparison

Positive actual high-good payment makes the upper buyers' common high
reduced slack small. Dual feasibility of a middle good then forces the
middle price to be at least half the high price up to an explicit error.
The independent positive-payment and zero mass-dual facts are retained as
their already named market hypotheses. No clearing contradiction is used
for this direction.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

/-- Elementary common-dual half-price estimate. The factor ten converts
high-option slack to price error using `β≥1/5`. -/
theorem middlePrice_ge_halfHigh_sub_error
    (ε P m β C E : ℝ)
    (hβ : 1 / 5 ≤ β)
    (hhigh : β * P - 1 ≤ 4 * ε * P * C)
    (hmiddle : 1 / 2 ≤ β * m)
    (herror : 10 * ε * P * C ≤ E) (hE : 0 ≤ E) :
    P / 2 - E ≤ m := by
  by_contra hnot
  have hdiff : 2 * E < P - 2 * m := by linarith
  have hdiff0 : 0 ≤ P - 2 * m := by linarith
  have hmul : (1 / 5 : ℝ) * (P - 2 * m) ≤
      β * (P - 2 * m) :=
    mul_le_mul_of_nonneg_right hβ hdiff0
  nlinarith [hmul, hhigh, hmiddle, herror]

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The named upper population and `P≤5` fit the separate comparison
budget `η_ref+25000kε` with a large numerical margin. -/
theorem upperBuyerFin_halfPriceError_le_comparisonTolerance
    (hG : G.IsAdmissible) (v : Fin n)
    (ε P : ℝ) (hε : 0 ≤ ε) (hP0 : 0 ≤ P) (hPhi : P ≤ 5) :
    10 * ε * P *
        ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) ≤
      ((s.referenceTolerance : ℚ) : ℝ) + 25000 * (s.k : ℝ) * ε := by
  have hdeg : (G.outNeighbors v).card ≤ 2 := (hG.2.2 v).2
  have hprod := Nat.mul_le_mul_left (4 * s.k) hdeg
  have hcardNat : (s.buyerSetFin G (s.upperBuyerSet G v)).card ≤
      8 * s.k := by
    rw [s.buyerSetFin_card G, s.upperBuyerSet_card G v]
    unfold upperBuyers
    omega
  have hcard :
      ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) ≤
        8 * (s.k : ℝ) := by exact_mod_cast hcardNat
  have hcard0 : (0 : ℝ) ≤
      ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) := by positivity
  have hεcard :
      ε * ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) ≤
        ε * (8 * (s.k : ℝ)) := by
    exact mul_le_mul_of_nonneg_left hcard hε
  have hPmul :
      P * (ε * ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ)) ≤
        5 * (ε * ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ)) :=
    mul_le_mul_of_nonneg_right hPhi (mul_nonneg hε hcard0)
  have href0 : (0 : ℝ) ≤ ((s.referenceTolerance : ℚ) : ℝ) := by
    exact_mod_cast (s.floor_referenceTolerance_window).1
  set_option maxRecDepth 4096 in nlinarith [hεcard, hPmul]

/-- Actual named upper-buyer high payment and dual feasibility give the
lower half of the sharp Claim 2 middle/high comparison. -/
theorem upperBuyerFin_middlePrice_ge_halfHigh_sub_comparisonTolerance
    (hG : G.IsAdmissible) (v : Fin n)
    (ε P m β μ : ℝ) (hε : 0 ≤ ε)
    (hP0 : 0 ≤ P) (hPhi : P ≤ 5)
    (hμ : μ = 0) (hβ : 1 / 5 ≤ β)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceH : ∀ g ∈ s.goodSetFin G hG (s.highGoodSet G v), p g = P)
    (hpriceM : ∀ g ∈ s.goodSetFin G hG (s.middleGoodSet G v), p g = m)
    (hdual : ∀ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p β μ)
    (hpositive : 1 / 2 ≤
      ∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.highGoodSet G v), p g * x i g)
    (i gM : Fin (s.marketSize G))
    (hi : i ∈ s.buyerSetFin G (s.upperBuyerSet G v))
    (hgM : gM ∈ s.goodSetFin G hG (s.middleGoodSet G v)) :
    P / 2 - (((s.referenceTolerance : ℚ) : ℝ) +
      25000 * (s.k : ℝ) * ε) ≤ m := by
  have hhigh := s.upperBuyer_highOptionSlack_le_of_positivePayment
    G hG v ε P β μ hε hP0 x p hHZ hpriceH hdual hpositive
  have hmiddle : 1 / 2 ≤ β * m := by
    have hfeasible := (hdual i hi).2.2.2.1 gM
    rw [s.upperBuyerFin_middleValue G hG v i gM hi hgM,
      hpriceM gM hgM, hμ] at hfeasible
    linarith
  have herror := s.upperBuyerFin_halfPriceError_le_comparisonTolerance
    G hG v ε P hε hP0 hPhi
  have herror0 : (0 : ℝ) ≤
      10 * ε * P *
        ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) := by
    positivity
  exact middlePrice_ge_halfHigh_sub_error
    ε P m β
    ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ)
    (((s.referenceTolerance : ℚ) : ℝ) + 25000 * (s.k : ℝ) * ε)
    hβ (by simpa only [hμ, add_zero] using hhigh) hmiddle herror
    (herror0.trans herror)

end ThresholdMarketScale
end FairDivision.FE.Hardness
