import FairDivision.Markets.HyllandZeckhauser.Support.HardnessRestrictedHZ

/-!
# Reduced-slack estimate for one approximate HZ buyer

Lemma 4.20 repeatedly bounds purchases of expensive options by their
positive reduced slack. This file states the demand-dual witness explicitly:
its existence and the bound `β ≤ 1` are separate LP obligations. Given such
a witness, the manuscript's `2 ε` row-slack estimate is elementary and does
not assume the unproved local price comparisons.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- An attained optimal dual for the individual unit-mass, unit-budget HZ
demand problem. The eventual existence theorem must derive this from finite
LP duality and a zero-price free filler. -/
def IsHZDemandDualOptimal {A : ℕ} (u : Fin A → ℝ)
    (p : Fin A → ℝ) (β μ : ℝ) : Prop :=
  0 ≤ β ∧ β ≤ 1 ∧ 0 ≤ μ ∧
  (∀ g, u g ≤ β * p g + μ) ∧
  ∃ y : Fin A → ℝ,
    IsHZBudgetBundle p y ∧
      (∑ g : Fin A, y g * u g) = β + μ

/-- Total reduced slack on buyer `i`'s allocated row. -/
def hzRowReducedSlack {A : ℕ} (u x : Fin A → Fin A → ℝ)
    (p : Fin A → ℝ) (i : Fin A) (β μ : ℝ) : ℝ :=
  ∑ g : Fin A, x i g * (β * p g + μ - u i g)

/-- Exact algebraic relation between allocated reduced slack, spending,
and utility. -/
theorem hzRowReducedSlack_eq {A : ℕ}
    (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hx : IsMatchingFractional x) (i : Fin A) (β μ : ℝ) :
    hzRowReducedSlack u x p i β μ =
      β * matchingSpending p x i + μ - crossValue u x i i := by
  unfold hzRowReducedSlack
  calc
    (∑ g : Fin A, x i g * (β * p g + μ - u i g)) =
        ∑ g : Fin A,
          (β * (x i g * p g) + μ * x i g - x i g * u i g) := by
            apply Finset.sum_congr rfl
            intro g _
            ring
    _ = β * matchingSpending p x i + μ - crossValue u x i i := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, matchingSpending, crossValue]
      rw [hx.2.1 i]
      ring

/-- The common `2 ε` allocated-slack estimate used before every positive
reduced-slack purchase bound in Lemma 4.20. -/
theorem hzRowReducedSlack_le_twoError {A : ℕ} (ε : ℝ)
    (hε : 0 ≤ ε) (u x : Fin A → Fin A → ℝ)
    (p : Fin A → ℝ)
    (hHZ : IsRestrictedApproxHZ ε u x p)
    (i : Fin A) (β μ : ℝ)
    (hdual : IsHZDemandDualOptimal (u i) p β μ) :
    hzRowReducedSlack u x p i β μ ≤ 2 * ε := by
  rcases hHZ with ⟨hx, _, _, hspend, hbest, _⟩
  rcases hdual with ⟨hβ0, hβ1, _, _, y, hy, hvalue⟩
  have hbest' := hbest i y hy
  rw [hvalue] at hbest'
  have hβspend : β * matchingSpending p x i ≤ β * (1 + ε) :=
    mul_le_mul_of_nonneg_left (hspend i) hβ0
  have hβε : β * ε ≤ ε := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hβ1) hε]
  rw [hzRowReducedSlack_eq u x p hx i β μ]
  nlinarith

end FairDivision.FE.Hardness
