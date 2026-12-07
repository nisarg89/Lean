import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZSlackPurchases

/-!
# Exact option-slack identities for the three-value HZ price chain

The source proof of quantitative local decoding compares a buyer's low,
middle, high, and reference options by expanding dual reduced slack. These
identities are elementary algebra. Their inequalities require the explicitly
listed dual feasibility and multiplier signs; no market price floor is
asserted here.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Reduced slack of a group whose utility is `value` and price is `price`. -/
def hzOptionSlack (β μ price value : ℝ) : ℝ :=
  β * price + μ - value

/-- Claim 1's floor-buyer low-option identity. The low option has value `a`;
the floor reference has value one. -/
theorem hzFloorLowSlack_identity (a q r β μ : ℝ) :
    hzOptionSlack β μ q a =
      β * (q - a * r) + (1 - a) * μ +
        a * hzOptionSlack β μ r 1 := by
  unfold hzOptionSlack
  ring

/-- The nonnegative extra terms make the low reduced slack dominate its
price-gap term. This is the inequality used to rule out an overly high low
price after the floor reference is nearly tight. -/
theorem hzFloorLowSlack_ge_priceGap (a q r β μ : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hμ : 0 ≤ μ)
    (href : 0 ≤ hzOptionSlack β μ r 1) :
    β * (q - a * r) ≤ hzOptionSlack β μ q a := by
  rw [hzFloorLowSlack_identity a q r β μ]
  have hfirst : 0 ≤ (1 - a) * μ :=
    mul_nonneg (sub_nonneg.mpr ha1) hμ
  have hsecond : 0 ≤ a * hzOptionSlack β μ r 1 :=
    mul_nonneg ha0 href
  linarith

/-- The same algebra relates the middle and high options of an upper
buyer: high utility is one and middle utility is `a`. -/
theorem hzUpperMiddleSlack_identity (a m p β μ : ℝ) :
    hzOptionSlack β μ m a =
      β * (m - a * p) + (1 - a) * μ +
        a * hzOptionSlack β μ p 1 := by
  unfold hzOptionSlack
  ring

/-- The upper-reference option obeys the corresponding high-price
comparison when its utility is also `a`. -/
theorem hzUpperReferenceSlack_identity (a r p β μ : ℝ) :
    hzOptionSlack β μ r a =
      β * (r - a * p) + (1 - a) * μ +
        a * hzOptionSlack β μ p 1 := by
  unfold hzOptionSlack
  ring

/-- The low/middle relation for a lower-link buyer. -/
theorem hzLowerLowSlack_identity (a q m β μ : ℝ) :
    hzOptionSlack β μ q a =
      β * (q - a * m) + (1 - a) * μ +
        a * hzOptionSlack β μ m 1 := by
  unfold hzOptionSlack
  ring

end FairDivision.FE.Hardness
