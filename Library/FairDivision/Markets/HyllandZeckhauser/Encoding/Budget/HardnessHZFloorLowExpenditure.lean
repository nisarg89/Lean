import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZOptionSlack

/-!
# Floor-buyer low expenditure above the floor switch

Claim 1 needs expenditure, rather than just mass, to be bounded even when
the low price is not yet bounded above. The low option's own price increases
its reduced slack. The two-regime estimate below is uniform in that price.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Division-free two-regime bound on floor-buyer low expenditure.
For low price at most four, the switch deficit controls spending; above
four, the option price itself controls spending. -/
theorem hzFloorUnboundedLowExpenditure_le_one
    (ε C q r β Δ σ E : ℝ)
    (hε : 0 ≤ ε) (hC : 0 ≤ C) (hq : 0 ≤ q) (hE : 0 ≤ E)
    (hr : r ≤ 21 / 10) (hβ : 1 / 4 ≤ β) (hΔ : 0 < Δ)
    (hCεΔ : C * ε ≤ Δ / 32)
    (hCε : C * ε ≤ 1 / 16)
    (hgap : β * Δ ≤ σ)
    (hslope : β * (q - r / 2) ≤ σ)
    (hspend : σ * E ≤ (2 * ε * C) * q) :
    E ≤ 1 := by
  have hβ0 : 0 ≤ β := by linarith
  by_cases hsmall : q ≤ 4
  · have hσ : Δ / 4 ≤ σ := by
      nlinarith [hgap,
        mul_nonneg (sub_nonneg.mpr (by linarith : 0 ≤ β - 1 / 4))
          (le_of_lt hΔ)]
    have hcharge : (2 * ε * C) * q ≤ 8 * (C * ε) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (by linarith : 0 ≤ 4 - q))
        (mul_nonneg hε hC)]
    have hcost : σ * E ≤ Δ / 4 := by
      nlinarith [hspend, hcharge, hCεΔ]
    have hσE := mul_le_mul_of_nonneg_right hσ hE
    by_contra hnot
    have hEgt : 1 < E := lt_of_not_ge hnot
    have hstrict : Δ / 4 < (Δ / 4) * E := by
      nlinarith [mul_pos (by linarith : 0 < E - 1) (by linarith : 0 < Δ / 4)]
    nlinarith [hσE, hcost, hstrict]
  · have hq4 : 4 < q := lt_of_not_ge hsmall
    have hhalf : q / 2 ≤ q - r / 2 := by linarith
    have hβhalf := mul_le_mul_of_nonneg_left hhalf hβ0
    have hσ : q / 8 ≤ σ := by
      nlinarith [hβhalf,
        mul_nonneg (sub_nonneg.mpr (by linarith : 0 ≤ β - 1 / 4)) hq]
    have hcharge : (2 * ε * C) * q ≤ q / 8 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (by linarith :
        0 ≤ 1 / 16 - C * ε)) hq]
    have hcost : σ * E ≤ q / 8 := hspend.trans hcharge
    have hσE := mul_le_mul_of_nonneg_right hσ hE
    by_contra hnot
    have hEgt : 1 < E := lt_of_not_ge hnot
    have hstrict : q / 8 < (q / 8) * E := by
      nlinarith [mul_pos (by linarith : 0 < E - 1) (by linarith : 0 < q / 8)]
    nlinarith [hσE, hcost, hstrict]

/-- The exact floor low-option identity supplies both price-independent
and price-growing slack bounds. -/
theorem hzFloorLowSlack_twoRegime
    (q r β μ Δ : ℝ)
    (hβ : 0 ≤ β) (hμ : 0 ≤ μ)
    (hΔ : r / 2 + Δ ≤ q)
    (href : 0 ≤ hzOptionSlack β μ r 1) :
    β * Δ ≤ hzOptionSlack β μ q (1 / 2) ∧
      β * (q - r / 2) ≤ hzOptionSlack β μ q (1 / 2) := by
  have hslope := hzFloorLowSlack_ge_priceGap
    (1 / 2) q r β μ (by norm_num) (by norm_num) hμ href
  have hmul := mul_le_mul_of_nonneg_left
    (show Δ ≤ q - r / 2 by linarith) hβ
  constructor
  · nlinarith [hslope, hmul]
  · simpa only [one_div_mul_eq_div] using hslope

end FairDivision.FE.Hardness
