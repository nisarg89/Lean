import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZUnboundedOptionPopulation
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdUpperApprovedSpending
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimOne.HardnessThresholdClaimOneHighSlack

/-!
# Actual upper-buyer alternative expenditure in Claim 1

The high option certifies a positive budget multiplier when the common
mass multiplier is zero. A half-value alternative at price `P` has reduced
slack growing with `P`; no a priori upper bound on `P` is assumed. The two
named alternative groups are specialized below.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- A common half-value option of the actual upper-buyer population costs
at most one hundred in total, even if its group price is unbounded. -/
theorem upperBuyerFin_halfValueGroupExpenditure_le_hundred
    (hG : G.IsAdmissible) (v : Fin n)
    (gH : Fin (s.marketSize G))
    (hgH : gH ∈ s.goodSetFin G hG (s.highGoodSet G v))
    (S : Finset (Fin (s.marketSize G)))
    (ε P pHigh β μ Δ : ℝ)
    (hε : 0 ≤ ε) (hP : 0 ≤ P)
    (hpHigh : pHigh ≤ 21 / 5) (hΔ : 0 < Δ)
    (hPgap : pHigh / 2 + Δ / 4 ≤ P)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceH : p gH = pHigh)
    (hprice : ∀ g ∈ S, p g = P)
    (hvalue : ∀ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
      ∀ g ∈ S, s.marketValueFin G hG i g = 1 / 2)
    (hdual : ∀ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p β μ)
    (hμ : μ = 0)
    (hCε : (s.upperBuyers (G.outNeighbors v).card : ℝ) * ε ≤ 1)
    (hCεΔ : (s.upperBuyers (G.outNeighbors v).card : ℝ) * ε ≤ Δ / 4) :
    (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
      ∑ g ∈ S, x i g * p g) ≤ 100 := by
  classical
  let I := s.buyerSetFin G (s.upperBuyerSet G v)
  have hI : I.Nonempty := by
    apply Finset.card_pos.mp
    rw [s.buyerSetFin_card G, s.upperBuyerSet_card G v]
    have hko := s.upperBuyerPopulation_ge_thousand G hG v
    omega
  obtain ⟨i, hi⟩ := hI
  have hβ0 : 0 ≤ β := (hdual i hi).1
  have hhigh : 0 ≤ hzOptionSlack β μ pHigh 1 := by
    have hfeasible := (hdual i hi).2.2.2.1 gH
    rw [s.upperBuyerFin_highValue G hG v i gH hi hgH,
      hpriceH] at hfeasible
    simpa only [hzOptionSlack] using sub_nonneg.mpr hfeasible
  have hβ : 1 / 5 ≤ β := by
    apply hzUpperBeta_ge_fifth_of_zeroMassMultiplier pHigh β hpHigh hβ0
    simpa [hμ] using hhigh
  have hβgap := mul_le_mul_of_nonneg_left hPgap hβ0
  have hgap : β * (Δ / 4) ≤ hzOptionSlack β μ P (1 / 2) := by
    rw [hzUpperMiddleSlack_identity (1 / 2) P pHigh β μ]
    nlinarith [hβgap, hhigh, hμ]
  have hCε' : (I.card : ℝ) * ε ≤ 1 := by
    dsimp only [I]
    rw [s.buyerSetFin_card G, s.upperBuyerSet_card G v]
    exact hCε
  have hCεΔ' : (I.card : ℝ) * ε ≤ Δ / 4 := by
    dsimp only [I]
    rw [s.buyerSetFin_card G, s.upperBuyerSet_card G v]
    exact hCεΔ
  exact hzHalfValuePopulation_expenditure_le_hundred
    ε P pHigh β μ Δ hε hP (hdual i hi).2.2.1
    hpHigh hβ hΔ (s.marketValueFin G hG) x p hHZ I S
    hCε' hCεΔ' hdual hprice hvalue hhigh hgap

/-- Actual upper-buyer middle spending is bounded under the high-price
deficit and the already staged Claim 1 middle floor. -/
theorem upperBuyerFin_middleExpenditure_le_hundred
    (hG : G.IsAdmissible) (v : Fin n)
    (gH : Fin (s.marketSize G))
    (hgH : gH ∈ s.goodSetFin G hG (s.highGoodSet G v))
    (ε rF m pHigh β μ Δ : ℝ)
    (hε : 0 ≤ ε) (hrF : rF ≤ 21 / 10)
    (hm : rF - 64 * ε ≤ m)
    (hp : pHigh ≤ 2 * rF - Δ)
    (hΔ : 256 * ε ≤ Δ) (hΔpos : 0 < Δ)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceH : p gH = pHigh)
    (hpriceM : ∀ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
      p g = m)
    (hdual : ∀ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p β μ)
    (hμ : μ = 0)
    (hCε : (s.upperBuyers (G.outNeighbors v).card : ℝ) * ε ≤ 1)
    (hCεΔ : (s.upperBuyers (G.outNeighbors v).card : ℝ) * ε ≤ Δ / 4) :
    (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
      ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
        x i g * p g) ≤ 100 := by
  have hpHigh : pHigh ≤ 21 / 5 := by linarith
  have hm0 : 0 ≤ m := by
    have hM := s.middleGoodSet_card G v
    have hpos : (s.middleGoodSet G v).Nonempty := by
      apply Finset.card_pos.mp
      rw [hM]
      have ho : 1 ≤ (G.outNeighbors v).card := (hG.2.2 v).1
      unfold middleGoods
      have hko : 28032 ≤ s.k * (G.outNeighbors v).card := by
        apply s.k_lower.trans
        simpa using Nat.mul_le_mul_left s.k ho
      simp only [Nat.mul_assoc]
      omega
    obtain ⟨g, hg⟩ := hpos
    have hg' := (s.mem_goodSetFin_iff G hG
      (s.middleGoodSet G v) ((s.goodEquivFin G hG) g)).mpr
      (by simpa using hg)
    have hpg := hHZ.2.1 ((s.goodEquivFin G hG) g)
    rw [hpriceM _ hg'] at hpg
    exact hpg
  have hgap : pHigh / 2 + Δ / 4 ≤ m := by linarith
  exact s.upperBuyerFin_halfValueGroupExpenditure_le_hundred
    G hG v gH hgH (s.goodSetFin G hG (s.middleGoodSet G v))
    ε m pHigh β μ Δ hε hm0 hpHigh hΔpos hgap
    x p hHZ hpriceH hpriceM
    (fun i hi g hg => s.upperBuyerFin_middleValue G hG v i g hi hg)
    hdual hμ hCε hCεΔ

/-- The upper-reference alternative obeys the same unbounded-price
expenditure bound; the reference ordering supplies its high-option gap. -/
theorem upperBuyerFin_referenceExpenditure_le_hundred
    (hG : G.IsAdmissible) (v : Fin n)
    (gH : Fin (s.marketSize G))
    (hgH : gH ∈ s.goodSetFin G hG (s.highGoodSet G v))
    (ε rF rU pHigh β μ Δ : ℝ)
    (hε : 0 ≤ ε) (hrF : rF ≤ 21 / 10)
    (hrU : rF ≤ rU)
    (hp : pHigh ≤ 2 * rF - Δ)
    (hΔpos : 0 < Δ)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceH : p gH = pHigh)
    (hpriceU : ∀ g ∈ s.goodSetFin G hG
      (s.upperReferenceGoodSet G v), p g = rU)
    (hdual : ∀ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p β μ)
    (hμ : μ = 0)
    (hCε : (s.upperBuyers (G.outNeighbors v).card : ℝ) * ε ≤ 1)
    (hCεΔ : (s.upperBuyers (G.outNeighbors v).card : ℝ) * ε ≤ Δ / 4) :
    (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
      ∑ g ∈ s.goodSetFin G hG (s.upperReferenceGoodSet G v),
        x i g * p g) ≤ 100 := by
  have hpHigh : pHigh ≤ 21 / 5 := by linarith
  have hrU0 : 0 ≤ rU := by
    have hU := s.upperReferenceGoodSet_nonempty G v
    obtain ⟨g, hg⟩ := hU
    have hg' := (s.mem_goodSetFin_iff G hG
      (s.upperReferenceGoodSet G v) ((s.goodEquivFin G hG) g)).mpr
      (by simpa using hg)
    have hpg := hHZ.2.1 ((s.goodEquivFin G hG) g)
    rw [hpriceU _ hg'] at hpg
    exact hpg
  have hgap : pHigh / 2 + Δ / 4 ≤ rU := by linarith
  exact s.upperBuyerFin_halfValueGroupExpenditure_le_hundred
    G hG v gH hgH
    (s.goodSetFin G hG (s.upperReferenceGoodSet G v))
    ε rU pHigh β μ Δ hε hrU0 hpHigh hΔpos hgap
    x p hHZ hpriceH hpriceU
    (fun i hi g hg => s.upperBuyerFin_referenceValue G hG v i g hi hg)
    hdual hμ hCε hCεΔ

end ThresholdMarketScale
end FairDivision.FE.Hardness
