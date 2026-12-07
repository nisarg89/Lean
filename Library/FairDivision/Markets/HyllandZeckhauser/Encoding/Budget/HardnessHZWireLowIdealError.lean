import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZWireDemandError
import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZAnyDualBudget

/-!
# Outgoing low-wire payment from high payment and near-budget spending

Claim 3 counts an outgoing wire's low-good payment as `K` minus its
ideal high-good payment.  Approximate HZ spending and the explicit wire
budget multiplier bound make this replacement quantitative.  The
two-group spending equality is supplied by the wire-row source lemma.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- In the Claim 1/2 price window, the explicit wire budget multiplier is
at least one tenth. -/
theorem hzWireBudgetMultiplier_ge_tenth (P q : ℝ)
    (hPlo : 7 / 2 ≤ P) (hPhi : P ≤ 5) (hq0 : 0 ≤ q)
    (hqhi : q ≤ 11 / 10) :
    1 / 10 ≤ hzWireBudgetMultiplier P q := by
  have hD : 0 < 2 * (P - q) := by linarith
  unfold hzWireBudgetMultiplier
  apply (le_div_iff₀ hD).2
  nlinarith

/-- The actual low payment is within `35ε` of `1−idealHigh` when the
two approved payments exhaust spending and the high payment has its
`25ε` estimate. -/
theorem hzWireLowPayment_error_of_fullBudget
    (ε spending actualLow actualHigh idealHigh : ℝ)
    (hε : 0 ≤ ε)
    (hlo : 1 - 10 * ε ≤ spending)
    (hhi : spending ≤ 1 + ε)
    (hsum : spending = actualLow + actualHigh)
    (hhigh : |actualHigh - idealHigh| ≤ 25 * ε) :
    |actualLow - (1 - idealHigh)| ≤ 35 * ε := by
  have hspend : |spending - 1| ≤ 10 * ε :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    |actualLow - (1 - idealHigh)| =
        |(spending - 1) - (actualHigh - idealHigh)| := by
          rw [hsum]
          congr 1
          ring
    _ ≤ |spending - 1| + |actualHigh - idealHigh| :=
      by
        simpa only [sub_zero, zero_sub, abs_neg] using
          (abs_sub_le (spending - 1) 0 (actualHigh - idealHigh))
    _ ≤ 35 * ε := by linarith

/-- With an optimal explicit wire dual, the approximate row spends at
least `1−10ε`, regardless of its positive mass multiplier. -/
theorem hzWireRow_spending_ge_one_sub_tenError {A : ℕ}
    (ε P q : ℝ) (hε : 0 ≤ ε)
    (hPlo : 7 / 2 ≤ P) (hPhi : P ≤ 5)
    (hq0 : 0 ≤ q) (hqhi : q ≤ 11 / 10)
    (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hHZ : IsRestrictedApproxHZ ε u x p)
    (i : Fin A)
    (hdual : IsHZDemandDualOptimal (u i) p
      (hzWireBudgetMultiplier P q) (hzWireMassMultiplier P q)) :
    1 - 10 * ε ≤ matchingSpending p x i := by
  have hβ := hzWireBudgetMultiplier_ge_tenth P q
    hPlo hPhi hq0 hqhi
  have hdef := hzBuyer_budgetDeficit_mul_beta_le_error_anyDual
    ε u x p hHZ i _ _ hdual
  by_cases hsp : matchingSpending p x i ≤ 1
  · have hmul := mul_le_mul_of_nonneg_right hβ
      (sub_nonneg.mpr hsp)
    nlinarith [hmul, hdef]
  · linarith

end FairDivision.FE.Hardness
