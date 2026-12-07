import FairDivision.Markets.HyllandZeckhauser.Support.HardnessSpendingComparison

/-!
# Restricted approximate Hylland–Zeckhauser source relation

This states the matching-market source problem used in Section 4. The
computational hardness of this relation, including the manuscript's
three-value group promises, is a separate formal obligation. These
predicates do not assume or assert that hardness.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A unit-mass nonnegative bundle that costs at most one at prices `p`. -/
def IsHZBudgetBundle {A : ℕ} (p y : Fin A → ℝ) : Prop :=
  (∀ g, 0 ≤ y g) ∧
  (∑ g : Fin A, y g = 1) ∧
  (∑ g : Fin A, p g * y g ≤ 1)

/-- Approximate utility maximization against every feasible budget bundle.
This universal inequality is equivalent to the paper's comparison with
`val_{u,p}(i)`, and avoids introducing a separate maximum construction. -/
def IsHZApproxBestResponse {A : ℕ} (ζ : ℝ)
    (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ) : Prop :=
  ∀ i : Fin A, ∀ y : Fin A → ℝ,
    IsHZBudgetBundle p y →
      (∑ g : Fin A, y g * u i g) ≤ crossValue u x i i + ζ

/-- The exact restriction: there is no expenditure on goods that an agent
values at zero. This is the paper's equality, with nonnegative terms. -/
def NoZeroValueExpenditure {A : ℕ}
    (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ) : Prop :=
  ∀ i : Fin A,
    (∑ g ∈ Finset.univ.filter (fun g : Fin A => u i g = 0),
      p g * x i g) = 0

/-- Under nonnegative prices and allocation entries, the summed exact
restriction is equivalent to forbidding each zero-value expenditure. -/
theorem noZeroValueExpenditure_iff_pointwise {A : ℕ}
    (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hx : ∀ i g, 0 ≤ x i g) (hp : ∀ g, 0 ≤ p g) :
    NoZeroValueExpenditure u x p ↔
      ∀ i g, u i g = 0 → p g * x i g = 0 := by
  classical
  constructor
  · intro h i g hzero
    have hnonneg : ∀ t ∈ Finset.univ.filter (fun t : Fin A => u i t = 0),
        0 ≤ p t * x i t := by
      intro t _
      exact mul_nonneg (hp t) (hx i t)
    exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp (h i) g
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero⟩)
  · intro h i
    apply Finset.sum_eq_zero
    intro g hg
    exact h i g (Finset.mem_filter.mp hg).2

/-- The restricted approximate HZ equilibrium relation in the manuscript.
Normalization is written as a zero-price item together with nonnegative
prices, equivalent to `min_g p_g = 0` in a nonempty market. -/
def IsRestrictedApproxHZ {A : ℕ} (ζ : ℝ)
    (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ) : Prop :=
  IsMatchingFractional x ∧
  (∀ g, 0 ≤ p g) ∧
  (∃ g, p g = 0) ∧
  (∀ i, matchingSpending p x i ≤ 1 + ζ) ∧
  IsHZApproxBestResponse ζ u x p ∧
  NoZeroValueExpenditure u x p

/-- The real interpretation of a rational restricted-HZ answer. -/
def IsRestrictedApproxHZRational {A : ℕ} (ζ : ℝ)
    (u : Fin A → Fin A → ℝ)
    (x : Fin A → Fin A → ℚ) (p : Fin A → ℚ) : Prop :=
  IsRestrictedApproxHZ ζ u
    (fun i g => (x i g : ℝ)) (fun g => (p g : ℝ))

end FairDivision.FE.Hardness
