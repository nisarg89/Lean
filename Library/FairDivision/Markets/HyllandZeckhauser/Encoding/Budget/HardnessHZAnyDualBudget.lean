import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZUpperBudgetError

/-!
# Near-budget expenditure without a zero mass multiplier

The lower-link row in Claim 3 can have a positive mass multiplier.  The
usual approximate-demand argument still gives a budget deficit bound:
row mass one cancels the mass multiplier between the dual objective and
the pointwise dual inequalities.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Approximate best response forces `β (1-spending) ≤ ε` for any attained
HZ demand dual.  In particular, no hypothesis `μ=0` is needed. -/
theorem hzBuyer_budgetDeficit_mul_beta_le_error_anyDual {A : ℕ}
    (ε : ℝ) (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hHZ : IsRestrictedApproxHZ ε u x p)
    (i : Fin A) (β μ : ℝ)
    (hdual : IsHZDemandDualOptimal (u i) p β μ) :
    β * (1 - matchingSpending p x i) ≤ ε := by
  obtain ⟨_, _, _, hfeasible, y, hy, hvalue⟩ := hdual
  have hnear := hHZ.2.2.2.2.1 i y hy
  rw [hvalue] at hnear
  have hutility : crossValue u x i i ≤
      β * matchingSpending p x i + μ := by
    unfold crossValue matchingSpending
    calc
      (∑ g : Fin A, x i g * u i g) ≤
          ∑ g : Fin A, x i g * (β * p g + μ) := by
            apply Finset.sum_le_sum
            intro g _
            exact mul_le_mul_of_nonneg_left (hfeasible g)
              (hHZ.1.1 i g)
      _ = β * (∑ g : Fin A, x i g * p g) +
          μ * (∑ g : Fin A, x i g) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro g _
        ring
      _ = β * (∑ g : Fin A, x i g * p g) + μ := by
        rw [hHZ.1.2.1 i, mul_one]
  nlinarith [hnear, hutility]

/-- A lower bound on the budget multiplier yields a near-full budget. -/
theorem hzBuyer_spending_ge_one_sub_sixError_anyDual {A : ℕ}
    (ε : ℝ) (hε : 0 ≤ ε)
    (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hHZ : IsRestrictedApproxHZ ε u x p)
    (i : Fin A) (β μ : ℝ)
    (hdual : IsHZDemandDualOptimal (u i) p β μ)
    (hβ : 1 / 6 ≤ β) :
    1 - 6 * ε ≤ matchingSpending p x i := by
  have hdef := hzBuyer_budgetDeficit_mul_beta_le_error_anyDual
    ε u x p hHZ i β μ hdual
  by_cases hsp : matchingSpending p x i ≤ 1
  · have hmul := mul_le_mul_of_nonneg_right hβ
      (sub_nonneg.mpr hsp)
    nlinarith [hmul, hdef]
  · linarith

/-- A pointwise `2/3` utility-per-price cap and one unit-value option
priced at most three force every optimal dual to have `β≥1/6`. -/
theorem hzBudgetMultiplier_ge_oneSixth_of_valueCap {A : ℕ}
    (u p : Fin A → ℝ) (β μ : ℝ)
    (hdual : IsHZDemandDualOptimal u p β μ)
    (hvalueCap : ∀ g, u g ≤ (2 / 3) * p g)
    (gM : Fin A) (hMvalue : u gM = 1)
    (hMprice : p gM ≤ 3) :
    1 / 6 ≤ β := by
  obtain ⟨hβ0, _, _, hfeasible, y, hy, hvalue⟩ := hdual
  have hopt : β + μ ≤ 2 / 3 := by
    rw [← hvalue]
    calc
      (∑ g : Fin A, y g * u g) ≤
          ∑ g : Fin A, y g * ((2 / 3) * p g) := by
            apply Finset.sum_le_sum
            intro g _
            exact mul_le_mul_of_nonneg_left (hvalueCap g) (hy.1 g)
      _ = (2 / 3) * (∑ g : Fin A, p g * y g) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro g _
        ring
      _ ≤ 2 / 3 := by
        have hbudget := hy.2.2
        nlinarith
  have hoption := hfeasible gM
  rw [hMvalue] at hoption
  have hcap : β * p gM ≤ β * 3 :=
    mul_le_mul_of_nonneg_left hMprice hβ0
  nlinarith [hopt, hoption, hcap]

end FairDivision.FE.Hardness
