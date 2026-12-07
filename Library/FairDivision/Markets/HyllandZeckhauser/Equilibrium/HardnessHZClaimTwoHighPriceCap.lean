import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoHighSlack

/-!
# Claim 2 high-price arithmetic

A positive high-good payment makes the high option nearly tight. The
upper-reference option then caps the high price. The self-referential
`ε P` term is absorbed using the explicit reference window and
population smallness. This module is
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Feasibility of the half-value reference option and approximate
high-option tightness give the fundamental high-price comparison. -/
theorem hzHighPrice_le_twiceReference_mul_error
    (P r β E : ℝ) (hP : 0 ≤ P) (hr : 0 ≤ r)
    (href : 1 / 2 ≤ β * r)
    (hhigh : β * P - 1 ≤ E) :
    P ≤ 2 * r * (1 + E) := by
  have hleft := mul_le_mul_of_nonneg_right href hP
  have hright := mul_le_mul_of_nonneg_left (show β * P ≤ 1 + E by linarith) hr
  nlinarith [hleft, hright]

/-- The manuscript's coarse reference window and `ε·population` bound
absorb the price occurring on both sides of the high-option estimate. -/
theorem hzHighPrice_le_five_of_reference_window
    (P r t : ℝ) (hP : 0 ≤ P) (hr : 0 ≤ r)
    (hrhi : r ≤ 21 / 10) (ht : 0 ≤ t) (hthi : t ≤ 1 / 200)
    (hprice : P ≤ 2 * r * (1 + 4 * t * P)) :
    P ≤ 5 := by
  have hfactor : 0 ≤ 1 + 4 * t * P := by nlinarith [mul_nonneg ht hP]
  have href := mul_le_mul_of_nonneg_right hrhi hfactor
  have hterr := mul_le_mul_of_nonneg_right hthi hP
  nlinarith [href, hterr]

/-- After absorbing the self-reference, the high price has an additive
`84·ε·population` error over twice the upper-reference price. -/
theorem hzHighPrice_le_twiceReference_add_error
    (P r t : ℝ) (hP : 0 ≤ P) (hr : 0 ≤ r)
    (hrhi : r ≤ 21 / 10) (ht : 0 ≤ t) (hthi : t ≤ 1 / 200)
    (hprice : P ≤ 2 * r * (1 + 4 * t * P)) :
    P ≤ 2 * r + 84 * t := by
  have hPfive := hzHighPrice_le_five_of_reference_window P r t
    hP hr hrhi ht hthi hprice
  have hfour : 4 * t * P ≤ 20 * t := by
    nlinarith [mul_nonneg ht (sub_nonneg.mpr hPfive)]
  have hfactor : 0 ≤ 4 * t * P := by nlinarith [mul_nonneg ht hP]
  have hfirst := mul_le_mul_of_nonneg_left hfour hr
  have hsecond := mul_le_mul_of_nonneg_right hrhi (show 0 ≤ 20 * t by positivity)
  nlinarith [hfirst, hsecond]

/-- High-option tightness also gives the easy, lower side of the
middle-price comparison. The opposite side uses the middle-group revenue
contradiction and is a separate Claim 2 gate. -/
theorem hzMiddlePrice_lower_of_highOption
    (P m β E : ℝ) (hP : 0 ≤ P) (hPfive : P ≤ 5)
    (hm : 0 ≤ m) (hE : 0 ≤ E)
    (hmiddle : 1 / 2 ≤ β * m)
    (hhigh : β * P - 1 ≤ E) :
    P / 2 - (5 / 2) * E ≤ m := by
  have hbasic := hzHighPrice_le_twiceReference_mul_error
    P m β E hP hm hmiddle hhigh
  by_cases hsmall : m ≤ P / 2
  · have hmul := mul_le_mul_of_nonneg_right hsmall hE
    have hPE := mul_le_mul_of_nonneg_right hPfive hE
    nlinarith [hmul, hPE]
  · linarith

/-- The two local comparisons imply the manuscript's quarter-price
encoding. The errors remain explicit and do not presuppose `q<1`. -/
theorem hzClaimTwo_quarterPrice_error
    (q m P E₁ E₂ : ℝ)
    (hqm : |q - m / 2| ≤ E₁)
    (hmP : |m - P / 2| ≤ E₂) :
    |q - P / 4| ≤ E₁ + E₂ / 2 := by
  have hqm' := abs_le.mp hqm
  have hmP' := abs_le.mp hmP
  apply abs_le.mpr
  constructor <;> nlinarith [hqm'.1, hqm'.2, hmP'.1, hmP'.2]

/-- The exact `U/4<1` gap must dominate all three errors. This explicit
smallness gate is what turns Claim 2's coarse `q≤11/10` into `q<1`. -/
theorem hzClaimTwo_lowPrice_lt_one_of_error_budget
    (q m P U η E_P E₁ E₂ γ : ℝ)
    (hU : U / 4 + γ = 1)
    (hP : P ≤ U + 2 * η + E_P)
    (hqm : |q - m / 2| ≤ E₁)
    (hmP : |m - P / 2| ≤ E₂)
    (hbudget : (2 * η + E_P) / 4 + E₁ + E₂ / 2 < γ) :
    q < 1 := by
  have hq := (abs_le.mp hqm).2
  have hm := (abs_le.mp hmP).2
  linarith

/-- One concrete sufficient error allocation for the exact strict gap.
This is a numerical target for the still-open `O(Kε)` comparisons, not a
claim that those bounds have already been proved from the market. -/
theorem hzClaimTwo_explicit_quarterGap_budget
    (δ η E_P E₁ E₂ : ℝ) (hδ : 0 < δ)
    (hη : η ≤ δ / 40000)
    (hEP : E_P ≤ δ / 100)
    (hE₁ : E₁ ≤ δ / 100)
    (hE₂ : E₂ ≤ δ / 100) :
    (2 * η + E_P) / 4 + E₁ + E₂ / 2 < δ / 16 := by
  linarith

end FairDivision.FE.Hardness
