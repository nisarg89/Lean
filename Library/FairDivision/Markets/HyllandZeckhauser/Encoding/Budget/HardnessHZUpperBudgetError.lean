import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZUpperApprovedSpending

/-!
# Error-scale approved spending for zero-mass-dual HZ buyers

Claim 3 needs an `O(ε)` budget deficit, rather than the fixed nine-tenths
bound used in Claim 1.  This is the sharp consequence of the same attained
optimal demand dual and restricted zero-value spending.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- With zero mass multiplier, approximate HZ best response and dual
feasibility give `β(1-spending) ≤ ε` for each buyer. -/
theorem hzBuyer_budgetDeficit_mul_beta_le_error {A : ℕ}
    (ε : ℝ) (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hHZ : IsRestrictedApproxHZ ε u x p)
    (i : Fin A) (β μ : ℝ)
    (hdual : IsHZDemandDualOptimal (u i) p β μ)
    (hμ : μ = 0) :
    β * (1 - matchingSpending p x i) ≤ ε := by
  rcases hHZ with ⟨hx, _, _, _, hbest, _⟩
  rcases hdual with ⟨_, _, _, hfeasible, y, hy, hvalue⟩
  have hnear := hbest i y hy
  rw [hvalue, hμ] at hnear
  have hutility : crossValue u x i i ≤
      β * matchingSpending p x i := by
    unfold crossValue matchingSpending
    calc
      (∑ g : Fin A, x i g * u i g) ≤
          ∑ g : Fin A, x i g * (β * p g) := by
            apply Finset.sum_le_sum
            intro g _
            have hg : u i g ≤ β * p g := by
              simpa [hμ] using hfeasible g
            exact mul_le_mul_of_nonneg_left hg (hx.1 i g)
      _ = β * (∑ g : Fin A, x i g * p g) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro g _
        ring
  nlinarith [hnear, hutility]

/-- The Claim 2 high-option lower bound `β≥1/5` converts the exact dual
budget inequality into a `5ε` per-buyer spending deficit. -/
theorem hzBuyer_spending_ge_one_sub_fiveError {A : ℕ}
    (ε : ℝ) (hε : 0 ≤ ε)
    (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hHZ : IsRestrictedApproxHZ ε u x p)
    (i : Fin A) (β μ : ℝ)
    (hdual : IsHZDemandDualOptimal (u i) p β μ)
    (hμ : μ = 0) (hβ : 1 / 5 ≤ β) :
    1 - 5 * ε ≤ matchingSpending p x i := by
  have hdef := hzBuyer_budgetDeficit_mul_beta_le_error
    ε u x p hHZ i β μ hdual hμ
  by_cases hsp : matchingSpending p x i ≤ 1
  · have hmul := mul_le_mul_of_nonneg_right hβ
      (sub_nonneg.mpr hsp)
    nlinarith [hmul, hdef]
  · linarith

/-- The same error-scale bound for a finite common-dual population on its
approved good set. -/
theorem hzPopulation_approvedExpenditure_ge_budgetMinusError {A : ℕ}
    (ε : ℝ) (hε : 0 ≤ ε)
    (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hHZ : IsRestrictedApproxHZ ε u x p)
    (I S : Finset (Fin A)) (β μ : ℝ)
    (hdual : ∀ i ∈ I, IsHZDemandDualOptimal (u i) p β μ)
    (hμ : μ = 0) (hβ : 1 / 5 ≤ β)
    (hzero : ∀ i ∈ I, ∀ g ∉ S, u i g = 0) :
    (I.card : ℝ) * (1 - 5 * ε) ≤
      ∑ i ∈ I, ∑ g ∈ S, p g * x i g := by
  classical
  calc
    (I.card : ℝ) * (1 - 5 * ε) =
        ∑ _i ∈ I, (1 - 5 * ε) := by simp [mul_sub]
    _ ≤ ∑ i ∈ I, matchingSpending p x i := by
      apply Finset.sum_le_sum
      intro i hi
      exact hzBuyer_spending_ge_one_sub_fiveError
        ε hε u x p hHZ i β μ (hdual i hi) hμ hβ
    _ = ∑ i ∈ I, ∑ g ∈ S, p g * x i g := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (hzApprovedExpenditure_eq_spending
        ε u x p hHZ i S (hzero i hi)).symm

end FairDivision.FE.Hardness
