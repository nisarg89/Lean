import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZClaimTwoMiddleRevenue
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZOptionSlack

/-!
# Claim 2 high-low comparison: low mass contradiction

When `q` is above half the middle price, lower-link low goods are
suboptimal. The same gap, after the Claim 1 middle floor, makes floor
buyers' low goods suboptimal. Their combined low mass cannot cover the
fixed 64-good excess over all outgoing wire buyers.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The lower-link low-option slack dominates the price gap above
`q=m/2`, even when the mass multiplier is positive. -/
theorem hzLowerLowSlack_ge_priceGap
    (q m β μ : ℝ)
    (hμ : 0 ≤ μ)
    (hmiddle : 0 ≤ hzOptionSlack β μ m 1) :
    β * (q - m / 2) ≤ hzOptionSlack β μ q (1 / 2) := by
  rw [hzLowerLowSlack_identity (1 / 2) q m β μ]
  have hterm₁ : 0 ≤ (1 - (1 / 2 : ℝ)) * μ := by nlinarith
  have hterm₂ : 0 ≤ (1 / 2 : ℝ) * hzOptionSlack β μ m 1 := by
    nlinarith
  linarith

/-- Claim 1's middle floor `m≥r_F−e` transports a strict gap above
`m/2` to a floor-buyer gap above `r_F/2`. -/
theorem hzLowAboveMiddle_implies_floorGap
    (q m rF e Δ : ℝ)
    (hmFloor : rF - e ≤ m)
    (hgap : m / 2 + Δ ≤ q)
    (he : e ≤ Δ) :
    rF / 2 + Δ / 2 ≤ q := by
  linarith

/-- Numerical use of the compiled population slack charge:
`σ·mass≤2 ε·population`. The explicit error-to-gap condition makes
its mass at most one. -/
theorem hzLowMass_le_one_of_slack_charge
    (β σ mass Δ t : ℝ)
    (hβ : 1 / 5 ≤ β) (hΔ : 0 < Δ)
    (hσ : β * Δ ≤ σ) (hmass : 0 ≤ mass)
    (ht : 0 ≤ t) (hsmall : 10 * t ≤ Δ)
    (hcharge : σ * mass ≤ 2 * t) :
    mass ≤ 1 := by
  have hβΔ : Δ / 5 ≤ β * Δ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hβ) (le_of_lt hΔ)]
  have hσpos : 0 ≤ σ := by linarith
  by_contra hn
  have hmassgt : 1 < mass := lt_of_not_ge hn
  have hprod : σ < σ * mass := by
    have hσstrict : 0 < σ := by linarith
    simpa only [mul_one] using mul_lt_mul_of_pos_left hmassgt hσstrict
  linarith

/-- If lower and floor buyers each take at most one low unit, while all
outgoing wires together take at most `oK`, they cannot clear the actual
low supply `oK+64`. This is the quantity argument in Claim 2, rather
than a price-weighted revenue comparison. -/
theorem hzClaimTwo_lowMass_contradiction
    (supply wireMass lowerMass floorMass wireCount : ℝ)
    (hclear : supply = wireMass + lowerMass + floorMass)
    (hsupply : wireCount + 64 ≤ supply)
    (hwire : wireMass ≤ wireCount)
    (hlower : lowerMass ≤ 1)
    (hfloor : floorMass ≤ 1) :
    False := by
  linarith

end FairDivision.FE.Hardness
