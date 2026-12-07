import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdUpperTargetValue
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZOptionSlack

/-!
# High-price gap forces upper-buyer alternative slack

This is the exact local algebra in Panageas et al., Lemma 4.20 Claim 1,
with `a=1/2` and the independently staged middle floor
`m ≥ r_F - 64 ε`. If the high price lies `Δ` below `2 r_F`, and the
upper reference is at least the floor reference, both alternative upper-buyer
options have reduced slack at least `β Δ/4` when `256 ε ≤ Δ`.

The market-specific reference ordering and the quantitative expenditure
contradiction are later obligations. This module is
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A high-price deficit makes both upper-buyer alternatives costly in
reduced slack. The coefficient `256` absorbs the previously staged `64 ε`
middle-price error with room for an explicit quarter-gap. -/
theorem hzUpperAlternativeSlack_of_highPriceDeficit
    (ε rF rU m pHigh β μ Δ : ℝ)
    (hε : 0 ≤ ε) (hβ : 0 ≤ β) (hμ : 0 ≤ μ)
    (hm : rF - 64 * ε ≤ m)
    (hrU : rF ≤ rU)
    (hp : pHigh ≤ 2 * rF - Δ)
    (hΔ : 256 * ε ≤ Δ)
    (hhigh : 0 ≤ hzOptionSlack β μ pHigh 1) :
    β * (Δ / 4) ≤ hzOptionSlack β μ m (1 / 2) ∧
      β * (Δ / 4) ≤ hzOptionSlack β μ rU (1 / 2) := by
  have hΔ0 : 0 ≤ Δ := by nlinarith
  have hgapM : Δ / 4 ≤ m - pHigh / 2 := by linarith
  have hgapR : Δ / 4 ≤ rU - pHigh / 2 := by linarith
  have hβM := mul_le_mul_of_nonneg_left hgapM hβ
  have hβR := mul_le_mul_of_nonneg_left hgapR hβ
  have hhalfMu : 0 ≤ (1 - (1 / 2 : ℝ)) * μ := by nlinarith
  have hhalfHigh : 0 ≤ (1 / 2 : ℝ) * hzOptionSlack β μ pHigh 1 := by
    nlinarith
  constructor
  · rw [hzUpperMiddleSlack_identity (1 / 2) m pHigh β μ]
    nlinarith [hβM]
  · rw [hzUpperReferenceSlack_identity (1 / 2) rU pHigh β μ]
    nlinarith [hβR]

namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The preceding option-slack estimate applies to the actual square-Fin
upper-buyer row, not just to an abstract three-value buyer. -/
theorem upperBuyerFin_alternativeSlack_of_highPriceDeficit
    (hG : G.IsAdmissible) (v : Fin n)
    (i gH gM gU : Fin (s.marketSize G))
    (hi : i ∈ s.buyerSetFin G (s.upperBuyerSet G v))
    (hgH : gH ∈ s.goodSetFin G hG (s.highGoodSet G v))
    (hgM : gM ∈ s.goodSetFin G hG (s.middleGoodSet G v))
    (hgU : gU ∈ s.goodSetFin G hG (s.upperReferenceGoodSet G v))
    (ε rF rU m pHigh β μ Δ : ℝ)
    (hε : 0 ≤ ε)
    (p : Fin (s.marketSize G) → ℝ)
    (hpH : p gH = pHigh) (hpM : p gM = m) (hpU : p gU = rU)
    (hdual : IsHZDemandDualOptimal (s.marketValueFin G hG i) p β μ)
    (hm : rF - 64 * ε ≤ m)
    (hrU : rF ≤ rU)
    (hp : pHigh ≤ 2 * rF - Δ)
    (hΔ : 256 * ε ≤ Δ) :
    β * (Δ / 4) ≤
        β * p gM + μ - s.marketValueFin G hG i gM ∧
      β * (Δ / 4) ≤
        β * p gU + μ - s.marketValueFin G hG i gU := by
  obtain ⟨hβ, _, hμ, hgoods, _⟩ := hdual
  have hH := hgoods gH
  rw [s.upperBuyerFin_highValue G hG v i gH hi hgH, hpH] at hH
  have hbase := hzUpperAlternativeSlack_of_highPriceDeficit
    ε rF rU m pHigh β μ Δ hε hβ hμ hm hrU hp hΔ
    (by simpa only [hzOptionSlack] using sub_nonneg.mpr hH)
  rw [s.upperBuyerFin_middleValue G hG v i gM hi hgM, hpM,
    s.upperBuyerFin_referenceValue G hG v i gU hi hgU, hpU]
  simpa only [hzOptionSlack] using hbase

end ThresholdMarketScale
end FairDivision.FE.Hardness
