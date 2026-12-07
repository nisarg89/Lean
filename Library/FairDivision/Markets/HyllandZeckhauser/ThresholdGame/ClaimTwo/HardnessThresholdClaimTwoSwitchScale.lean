import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoQuarterPrice
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimThree.HardnessThresholdClaimThreePriceSwitch
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimOne.HardnessThresholdClaimOneTwoEqualizedWindow

/-!
# Claim 2 comparison accuracy at the decoding switch

The switch in Lemma 4.20 has width `(U-L)/200`.  This file performs the
numerical absorption needed by the floor and alternative spending arguments.
The two *market* comparisons `|q-m/2|` and `|m-P/2|` are explicit inputs:
the existing one-sided clearing contradictions do not yet prove them at this
accuracy.  All source here is uncompiled;
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

/-- Two sharp Claim 2 comparisons imply a quarter-price error of at most
three halves of the common error budget. -/
theorem quarterPrice_error_of_sharpClaimTwo
    (q m P η : ℝ)
    (hqm : |q - m / 2| ≤ η)
    (hmP : |m - P / 2| ≤ η) :
    |q - P / 4| ≤ 3 * η / 2 := by
  have h := hzClaimTwo_quarterPrice_error q m P η η hqm hmP
  linarith

/-- A relative error of `1/10000` of the endpoint gap is smaller than
both switch-side spending margins for `κ=1/200`. -/
theorem sharpClaimTwo_switchBudgets
    (L U η : ℝ)
    (hgap : 0 < U - L)
    (hη : η ≤ (U - L) / 10000) :
    2 * η ≤ ((1 : ℝ) / 200) * (U - L) / 8 ∧
      2 * η ≤ ((1 : ℝ) / 200) * (U - L) / 4 := by
  constructor <;> nlinarith

/-- The two sharp comparison errors and the floor-reference error yield
the exact two floor-side price gaps required by the switch proof. -/
theorem floorSwitchGaps_of_sharpClaimTwo
    (L U P q m rF η : ℝ)
    (hgap : 0 < U - L)
    (hη : η ≤ (U - L) / 10000)
    (hswitch : (1 : ℝ) / 200 < clipUnit ((P - L) / (U - L)))
    (hqm : |q - m / 2| ≤ η)
    (hmP : |m - P / 2| ≤ η)
    (hrF : rF ≤ L / 2 + η) :
    ((1 : ℝ) / 200) * (U - L) / 8 ≤ q - rF / 2 ∧
      ((1 : ℝ) / 200) * (U - L) / 4 ≤ m - rF := by
  have hq : |q - P / 4| ≤ 3 * η / 2 :=
    quarterPrice_error_of_sharpClaimTwo q m P η hqm hmP
  have hbudget := sharpClaimTwo_switchBudgets L U η hgap hη
  have hbudgetQ : 3 * η / 2 + η / 2 ≤
      ((1 : ℝ) / 200) * (U - L) / 8 := by
    convert hbudget.1 using 1 <;> ring
  exact floorPriceGaps_of_switch_with_comparison_errors
    L U P q m rF (1 / 200) (3 * η / 2) η η
    hgap (by norm_num) hswitch hq hmP hrF hbudgetQ (by linarith [hbudget.2])

/-- The lower windows on the middle and upper-reference groups yield
the opposite two switch gaps with the same effective tolerance. -/
theorem alternativeSwitchGaps_of_sharpClaimTwo
    (L U P m rU η : ℝ)
    (hgap : 0 < U - L)
    (hη : η ≤ (U - L) / 10000)
    (hswitch : clipUnit ((P - L) / (U - L)) < 1 - (1 : ℝ) / 200)
    (hm : U / 2 - η ≤ m)
    (hrU : U / 2 - η ≤ rU) :
    P / 2 + ((1 : ℝ) / 200) * (U - L) / 4 ≤ m ∧
      P / 2 + ((1 : ℝ) / 200) * (U - L) / 4 ≤ rU := by
  have hsmall : η ≤ ((1 : ℝ) / 200) * (U - L) / 4 := by
    nlinarith [hη, hgap]
  exact alternativePriceGaps_of_switch_with_lower_windows
    L U P m rU (1 / 200) η η hgap (by norm_num)
    hswitch hm hrU hsmall hsmall

/-- The strict low-price cutoff follows from the quarter-price error,
the high endpoint and the same relative tolerance. -/
theorem lowPrice_lt_one_of_sharpClaimTwo_window
    (L U q m P η : ℝ)
    (hgap : 0 < U - L)
    (hquarter : U / 4 + (U - L) / 8 = 1)
    (hη : η ≤ (U - L) / 10000)
    (hP : P ≤ U + η)
    (hqm : |q - m / 2| ≤ η)
    (hmP : |m - P / 2| ≤ η) :
    q < 1 := by
  have hq := quarterPrice_error_of_sharpClaimTwo q m P η hqm hmP
  have hqhi := (abs_le.mp hq).2
  nlinarith [hη, hgap, hP, hquarter]

/-- Manuscript-scale specialization of the strict low-price conclusion.
The effective-window upper bound is obtained from the actual restricted-HZ
market in a separate theorem; only sharp Claim 2 comparisons remain here. -/
theorem lowPrice_lt_one_of_effectiveWindow_sharpClaimTwo
    (s : ThresholdMarketScale) (q m P η : ℝ)
    (hη : η ≤ (((s.upperEndpoint : ℚ) : ℝ) -
        ((s.lowerEndpoint : ℚ) : ℝ)) / 10000)
    (hP : P ≤ (s.upperEndpoint : ℝ) + η)
    (hqm : |q - m / 2| ≤ η)
    (hmP : |m - P / 2| ≤ η) :
    q < 1 := by
  have hgap : (0 : ℝ) <
      (s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ) := by
    exact_mod_cast s.endpointGap_pos
  have hquarter : (s.upperEndpoint : ℝ) / 4 +
      ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ)) / 8 = 1 := by
    have hgapEq : (s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ) =
        1 / (2 * (s.k : ℝ)) := by
      have hcast := congrArg (fun q : ℚ => (q : ℝ)) s.endpointGap_eq
      simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_mul,
        Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat] using hcast
    rw [hgapEq]
    have hk : (0 : ℝ) < (s.k : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 28032) s.k_lower)
    convert s.upperEndpoint_quarter_gap using 1 <;>
      field_simp [ne_of_gt hk] <;> ring
  exact lowPrice_lt_one_of_sharpClaimTwo_window
    (s.lowerEndpoint : ℝ) (s.upperEndpoint : ℝ) q m P η
    hgap hquarter (by simpa using hη) hP hqm hmP

end ThresholdMarketScale
end FairDivision.FE.Hardness
