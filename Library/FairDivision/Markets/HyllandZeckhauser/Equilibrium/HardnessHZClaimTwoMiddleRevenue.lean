import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZClaimTwoHighPriceCap

/-!
# Claim 2 reverse middle-price comparison: numerical core

If the middle price exceeds half the high price by a gap, upper and
floor buyers have positive middle-option reduced slack. Their middle
expenditure is small even if the middle price itself grows with the gap.
The remaining lower-link budgets cannot cover the manuscript's middle
revenue margin. These are source-staged algebraic lemmas; focused Lean
build and axiom audit are pending.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A positive middle-option slack bounds population expenditure by one.
The price cap is the Claim 2 `P≤5` result; `m≤5/2+Δ` is the relevant
branch of the strict comparison. The concrete population/error hierarchy
will be discharged separately for upper and floor buyers. -/
theorem hzMiddleExpenditure_le_one_of_slack_gap
    (m β σ E Δ t : ℝ)
    (hβ : 1 / 5 ≤ β) (hΔ : 0 < Δ)
    (hσ : β * Δ ≤ σ) (hE : 0 ≤ E)
    (hm : m ≤ 5 / 2 + Δ)
    (ht : 0 ≤ t) (htsmall : t ≤ 1 / 100)
    (hgap : 100 * t ≤ Δ)
    (hcharge : σ * E ≤ 2 * t * m) :
    E ≤ 1 := by
  have hβΔ : Δ / 5 ≤ β * Δ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hβ) (le_of_lt hΔ)]
  have hσpos : 0 ≤ σ := by linarith
  have htop : 2 * t * m ≤ 5 * t + 2 * t * Δ := by
    nlinarith [mul_nonneg ht (sub_nonneg.mpr hm)]
  have hfirst : 5 * t ≤ Δ / 20 := by linarith
  have hsecond : 2 * t * Δ ≤ Δ / 50 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr htsmall) (le_of_lt hΔ)]
  by_contra hn
  have hEgt : 1 < E := lt_of_not_ge hn
  have hprod : σ ≤ σ * E := by
    nlinarith [mul_nonneg hσpos (sub_nonneg.mpr (le_of_lt hEgt))]
  linarith

/-- Pure middle-revenue contradiction. It uses the *actual* small
lower-link count rather than a fictitious bound by one on all lower-link
budgets. The count inequality `c≥b` is far weaker than the manuscript's
actual `c≫b` scale. -/
theorem hzClaimTwo_middleRevenue_contradiction
    (revenue lower upper floor b c ε : ℝ)
    (hidentity : revenue = lower + upper + floor)
    (hmargin : c + 10 ≤ revenue)
    (hlower : lower ≤ b * (1 + ε))
    (hupper : upper ≤ 1) (hfloor : floor ≤ 1)
    (hcounts : b ≤ c) (hsmall : b * ε ≤ 1) :
    False := by
  nlinarith

/-- Contrapositive form used in the reverse comparison: whenever the
strict gap would bound the two selected populations by one, at least
one of the revenue-margin or lower-budget premises must fail. -/
theorem hzClaimTwo_middleGap_not_all_small
    (revenue lower upper floor b c ε : ℝ)
    (hidentity : revenue = lower + upper + floor)
    (hmargin : c + 10 ≤ revenue)
    (hlower : lower ≤ b * (1 + ε))
    (hcounts : b ≤ c) (hsmall : b * ε ≤ 1) :
    ¬ (upper ≤ 1 ∧ floor ≤ 1) := by
  rintro ⟨hupper, hfloor⟩
  exact hzClaimTwo_middleRevenue_contradiction
    revenue lower upper floor b c ε hidentity hmargin hlower
    hupper hfloor hcounts hsmall

end FairDivision.FE.Hardness
