import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimOne.HardnessThresholdClaimOneHighMass

/-!
# Expenditure control when an alternative HZ price is unbounded

The Claim 1 high-floor argument cannot turn a mass bound into an expenditure
bound by assuming a fixed cap on middle or upper-reference prices. This
numerical lemma uses the option slack twice: a deficit-gap floor controls
prices at most ten, and the slope in the option's own price controls prices
above ten. The premises are division-free and match the population
expenditure bound from `hzPopulationExpenditure_mul_slack_le_twoError_mul_price`.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A single alternative group's aggregate expenditure is at most one
hundred even if its common price `P` is unbounded. Here `C` is the buyer
population, `σ` its uniform reduced-slack floor, and `E` its expenditure.
The two scale premises `Cε ≤ 1` and `Cε ≤ Δ/4` are the explicit small-error
requirements supplied later by the manuscript's `K²ε` choice. -/
theorem hzUnboundedOptionExpenditure_le_hundred
    (ε C P pHigh β Δ σ E : ℝ)
    (hε : 0 ≤ ε) (hC : 0 ≤ C) (hP : 0 ≤ P) (hE : 0 ≤ E)
    (hpHigh : pHigh ≤ 21 / 5)
    (hβ : 1 / 5 ≤ β) (hΔ : 0 < Δ)
    (hCε : C * ε ≤ 1) (hCεΔ : C * ε ≤ Δ / 4)
    (hgap : β * (Δ / 4) ≤ σ)
    (hprice : β * (P - pHigh / 2) ≤ σ)
    (hspend : σ * E ≤ (2 * ε * C) * P) :
    E ≤ 100 := by
  have hβ0 : 0 ≤ β := by linarith
  have hσgap : Δ / 20 ≤ σ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (by linarith : 0 ≤ β - 1 / 5))
      (le_of_lt hΔ)]
  by_cases hsmall : P ≤ 10
  · have hcharge : (2 * ε * C) * P ≤ 20 * (C * ε) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (show 0 ≤ 10 - P by linarith))
        (mul_nonneg hε hC)]
    have hcost : σ * E ≤ 5 * Δ := by nlinarith [hspend, hcharge]
    have hσE := mul_le_mul_of_nonneg_right hσgap hE
    by_contra hnot
    have hEhi : 100 < E := lt_of_not_ge hnot
    have hΔE : 100 * (Δ / 20) < (Δ / 20) * E := by
      simpa only [mul_comm] using
        mul_lt_mul_of_pos_left hEhi (by linarith : 0 < Δ / 20)
    nlinarith [hσE, hcost, hΔE]
  · have hPbig : 10 < P := lt_of_not_ge hsmall
    have hhalfgap : P / 2 ≤ P - pHigh / 2 := by linarith
    have hβgap := mul_le_mul_of_nonneg_left hhalfgap hβ0
    have hσprice : P / 10 ≤ σ := by
      nlinarith [hβgap,
        mul_nonneg (sub_nonneg.mpr (by linarith : 0 ≤ β - 1 / 5)) hP]
    have hcharge : (2 * ε * C) * P ≤ 2 * P := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (by linarith : 0 ≤ 1 - C * ε)) hP]
    have hcost : σ * E ≤ 2 * P := hspend.trans hcharge
    have hσE := mul_le_mul_of_nonneg_right hσprice hE
    by_contra hnot
    have hEhi : 100 < E := lt_of_not_ge hnot
    have hPE : 100 * (P / 10) < (P / 10) * E := by
      simpa only [mul_comm] using
        mul_lt_mul_of_pos_left hEhi (by linarith : 0 < P / 10)
    nlinarith [hσE, hcost, hPE]

end FairDivision.FE.Hardness
