import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessPriceThreshold
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessSpendingComparison

/-!
# Utility of a recovered unit bundle

The restricted-HZ recovery tests a source bundle at prices after the
small-price cutoff. Its cost before the cutoff rises by at most `ρ`.
Dual feasibility and the near-unit spending bound then control its
utility. The theorem is formulated for any finite matching market;
expanded-source coding is applied separately.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Under the manuscript's small-parameter regime, the dual
comparison error is below `5ρ`. -/
theorem budgetUtility_error_lt_fiveRho
    (ρ σ : ℝ) (hρ : 0 < ρ)
    (hρsmall : ρ ≤ 1 / 100)
    (hσ : σ ≤ ρ / 10000) :
    (2 * ρ + σ) / (1 - 2 * ρ) < 5 * ρ := by
  have hdenom : 0 < 1 - 2 * ρ := by linarith
  have hsq := mul_le_mul_of_nonneg_left hρsmall (le_of_lt hρ)
  apply (div_lt_iff₀ hdenom).2
  nlinarith [hσ, hsq]

/-- The scalar part of the existing dual test, shared by both manuscript
weight floors. `lower` is the actual positive welfare-weight lower bound. -/
theorem budgetUtility_of_dual_test
    (Ux Uy weight potential spending slack ρ σ lower : ℝ)
    (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hLower : 0 < lower)
    (hWeight : lower ≤ weight)
    (hDual : weight * Uy ≤ potential + (1 + ρ))
    (hIdentity : slack = potential + spending - weight * Ux)
    (hSpending : 1 - ρ ≤ spending) (hSlack : slack ≤ σ) :
    Uy ≤ Ux + (2 * ρ + σ) / lower := by
  have hGain : weight * (Uy - Ux) ≤ 2 * ρ + σ := by
    nlinarith [hDual, hIdentity, hSpending, hSlack]
  have hNum : 0 ≤ 2 * ρ + σ := by linarith
  by_cases hNonpos : Uy ≤ Ux
  · have hFrac : 0 ≤ (2 * ρ + σ) / lower := div_nonneg hNum hLower.le
    linarith
  · have hPositive : 0 ≤ Uy - Ux := by linarith
    have hScaled := mul_le_mul_of_nonneg_right hWeight hPositive
    have hBound : lower * (Uy - Ux) ≤ 2 * ρ + σ := by
      nlinarith [hScaled, hGain]
    have hDiv : Uy - Ux ≤ (2 * ρ + σ) / lower :=
      (le_div_iff₀ hLower).mpr (by simpa only [mul_comm] using hBound)
    linarith

/-- The current utility-two weight floor contributes the factor two.
The exact small-rho assumptions still give the manuscript's strict 5*rho. -/
theorem budgetUtility_error_lt_fiveRho_two
    (ρ σ : ℝ) (hρ : 0 < ρ)
    (hρsmall : ρ ≤ 1 / 100) (hσ : σ ≤ ρ / 10000) :
    2 * (2 * ρ + σ) / (1 - 2 * ρ) < 5 * ρ := by
  have hDenom : 0 < 1 - 2 * ρ := by linarith
  have hSquare := mul_le_mul_of_nonneg_left hρsmall hρ.le
  apply (div_lt_iff₀ hDenom).mpr
  nlinarith

/-- Itemwise dual feasibility also bounds an arbitrary nonnegative
bundle of mass one, not only a row of the chosen matching. -/
theorem matchingPriceSupport_unitBundle_bound {A : ℕ}
    (w : Fin A → Fin A → ℝ) (α ξ p : Fin A → ℝ)
    (hdual : ∀ i g, α i * w i g ≤ ξ i + p g)
    (y : Fin A → ℝ)
    (hy : ∀ g, 0 ≤ y g)
    (hmass : (∑ g : Fin A, y g) = 1)
    (i : Fin A) :
    α i * (∑ g : Fin A, y g * w i g) ≤
      ξ i + ∑ g : Fin A, y g * p g := by
  calc
    α i * (∑ g : Fin A, y g * w i g) =
        ∑ g : Fin A, y g * (α i * w i g) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro g _
          ring
    _ ≤ ∑ g : Fin A, y g * (ξ i + p g) := by
      apply Finset.sum_le_sum
      intro g _
      exact mul_le_mul_of_nonneg_left (hdual i g) (hy g)
    _ = ξ i + ∑ g : Fin A, y g * p g := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        hmass, one_mul]

/-- If the cutoff bundle costs at most one, its original price is at
most `1+ρ`. -/
theorem unitBundle_originalCost_le {A : ℕ}
    (p q y : Fin A → ℝ) (ρ : ℝ)
    (hy : ∀ g, 0 ≤ y g)
    (hmass : (∑ g : Fin A, y g) = 1)
    (hpq : ∀ g, p g - q g ≤ ρ)
    (hbudget : (∑ g : Fin A, y g * q g) ≤ 1) :
    (∑ g : Fin A, y g * p g) ≤ 1 + ρ := by
  calc
    (∑ g : Fin A, y g * p g) ≤
        ∑ g : Fin A, y g * (q g + ρ) := by
          apply Finset.sum_le_sum
          intro g _
          exact mul_le_mul_of_nonneg_left (by linarith [hpq g]) (hy g)
    _ = (∑ g : Fin A, y g * q g) + ρ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        hmass, one_mul]
    _ ≤ 1 + ρ := by linarith

/-- Manuscript recovery bound: a unit source bundle affordable after
the price cutoff is within `(2ρ+σ)/(1-2ρ)` of the current utility.
The weights, spending, and slack hypotheses are the normalized
expanded-market bounds. -/
theorem matchingPriceSupport_budgetUtility {A : ℕ}
    (w x : Fin A → Fin A → ℝ)
    (α ξ p s q y : Fin A → ℝ)
    (ρ σ : ℝ)
    (hsupport : IsMatchingPriceSupport w x α ξ p s)
    (hy : ∀ g, 0 ≤ y g)
    (hmass : (∑ g : Fin A, y g) = 1)
    (hpq : ∀ g, p g - q g ≤ ρ)
    (hbudget : (∑ g : Fin A, y g * q g) ≤ 1)
    (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (hdenom : 0 < 1 - 2 * ρ)
    (i : Fin A)
    (hweight : 1 - 2 * ρ ≤ α i)
    (hspend : 1 - ρ ≤ matchingSpending p x i)
    (hslack : s i ≤ σ) :
    (∑ g : Fin A, y g * w i g) ≤
      crossValue w x i i + (2 * ρ + σ) / (1 - 2 * ρ) := by
  let Uy : ℝ := ∑ g : Fin A, y g * w i g
  let Ux : ℝ := crossValue w x i i
  let Py : ℝ := ∑ g : Fin A, y g * p g
  have hdual : α i * Uy ≤ ξ i + Py :=
    matchingPriceSupport_unitBundle_bound w α ξ p hsupport.1 y hy hmass i
  have hcost : Py ≤ 1 + ρ :=
    unitBundle_originalCost_le p q y ρ hy hmass hpq hbudget
  have hslackEq := hsupport.2 i
  exact budgetUtility_of_dual_test Ux Uy (α i) (ξ i)
    (matchingSpending p x i) (s i) ρ σ (1 - 2 * ρ)
    hρ hσ hdenom hweight (by linarith [hdual, hcost])
    hslackEq hspend hslack


/-- The previous utility estimate applied to the manuscript's
pointwise small-price cutoff. -/
theorem matchingPriceSupport_cutoffBudgetUtility {A : ℕ}
    (w x : Fin A → Fin A → ℝ)
    (α ξ p s y : Fin A → ℝ)
    (ρ σ : ℝ)
    (hsupport : IsMatchingPriceSupport w x α ξ p s)
    (hy : ∀ g, 0 ≤ y g)
    (hmass : (∑ g : Fin A, y g) = 1)
    (hbudget :
      (∑ g : Fin A, y g * priceAfterCutoff p ρ g) ≤ 1)
    (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (hdenom : 0 < 1 - 2 * ρ)
    (i : Fin A)
    (hweight : 1 - 2 * ρ ≤ α i)
    (hspend : 1 - ρ ≤ matchingSpending p x i)
    (hslack : s i ≤ σ) :
    (∑ g : Fin A, y g * w i g) ≤
      crossValue w x i i + (2 * ρ + σ) / (1 - 2 * ρ) := by
  exact matchingPriceSupport_budgetUtility w x α ξ p s
    (priceAfterCutoff p ρ) y ρ σ hsupport hy hmass
    (fun g => priceAfterCutoff_loss_le p ρ hρ g)
    hbudget hρ hσ hdenom i hweight hspend hslack

end FairDivision.FE.Hardness
