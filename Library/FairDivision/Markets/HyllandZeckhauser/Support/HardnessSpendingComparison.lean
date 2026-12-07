import FairDivision.Markets.Matching.HardnessMatchingBasics

/-!
# Supporting-price spending comparisons for the robust hardness reduction

The common-improvement LP will produce these itemwise dual inequalities and
slack identities. The results here are the manuscript's elementary conversion
from them to pairwise spending bounds. No LP existence claim is made here.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Expenditure of a row in a fractional matching allocation. -/
def matchingSpending {A : ℕ} (p : Fin A → ℝ)
    (x : Fin A → Fin A → ℝ) (i : Fin A) : ℝ :=
  ∑ g : Fin A, x i g * p g

/-- The dual-feasibility and exact-slack part of the paper's
common-improvement dual witness. Nonnegativity and normalization of the
witness are stated separately where the quantitative estimates use them. -/
def IsMatchingPriceSupport {A : ℕ}
    (w x : Fin A → Fin A → ℝ)
    (α ξ p s : Fin A → ℝ) : Prop :=
  (∀ i g, α i * w i g ≤ ξ i + p g) ∧
  (∀ i, s i = ξ i + matchingSpending p x i -
    α i * crossValue w x i i)

/-- A feasible matching row turns itemwise dual feasibility into a
bundle-level price bound. -/
theorem matchingPriceSupport_bundle_bound {A : ℕ}
    (w x : Fin A → Fin A → ℝ)
    (α ξ p s : Fin A → ℝ)
    (hx : IsMatchingFractional x)
    (hsupport : IsMatchingPriceSupport w x α ξ p s)
    (i j : Fin A) :
    α i * crossValue w x i j ≤ ξ i + matchingSpending p x j := by
  calc
    α i * crossValue w x i j =
        ∑ g : Fin A, x j g * (α i * w i g) := by
          simp only [crossValue, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro g _
          ring
    _ ≤ ∑ g : Fin A, x j g * (ξ i + p g) := by
      apply Finset.sum_le_sum
      intro g _
      exact mul_le_mul_of_nonneg_left (hsupport.1 i g) (hx.1 j g)
    _ = ξ i + matchingSpending p x j := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [hx.2.1 j]
      simp [matchingSpending]

/-- Every supporting-price slack is nonnegative on a feasible row. -/
theorem matchingPriceSupport_slack_nonneg {A : ℕ}
    (w x : Fin A → Fin A → ℝ)
    (α ξ p s : Fin A → ℝ)
    (hx : IsMatchingFractional x)
    (hsupport : IsMatchingPriceSupport w x α ξ p s)
    (i : Fin A) : 0 ≤ s i := by
  have hdual := matchingPriceSupport_bundle_bound w x α ξ p s hx hsupport i i
  have hslack := hsupport.2 i
  linarith

/-- A universally desirable good has a price at least the agent's
spending plus the weighted gap below utility one, up to her slack. -/
theorem universalGood_price_gap {A : ℕ}
    (w x : Fin A → Fin A → ℝ)
    (α ξ p s : Fin A → ℝ)
    (hsupport : IsMatchingPriceSupport w x α ξ p s)
    (i g : Fin A) (hgood : w i g = 1) :
    α i * (1 - crossValue w x i i) - s i ≤
      p g - matchingSpending p x i := by
  have hdual := hsupport.1 i g
  rw [hgood] at hdual
  have hslack := hsupport.2 i
  nlinarith

/-- The first inequality in the manuscript's adjacent-agent spending
comparison, valid for any two agents. -/
theorem matchingSpending_lower_bound {A : ℕ}
    (w x : Fin A → Fin A → ℝ)
    (α ξ p s : Fin A → ℝ)
    (hx : IsMatchingFractional x)
    (hsupport : IsMatchingPriceSupport w x α ξ p s)
    (i j : Fin A) :
    α i * (crossValue w x i j - crossValue w x i i) - s i ≤
      matchingSpending p x j - matchingSpending p x i := by
  have hdual := matchingPriceSupport_bundle_bound w x α ξ p s hx hsupport i j
  have hslack := hsupport.2 i
  nlinarith

/-- The second inequality in the manuscript's adjacent-agent spending
comparison, valid for any two agents. -/
theorem matchingSpending_upper_bound {A : ℕ}
    (w x : Fin A → Fin A → ℝ)
    (α ξ p s : Fin A → ℝ)
    (hx : IsMatchingFractional x)
    (hsupport : IsMatchingPriceSupport w x α ξ p s)
    (i j : Fin A) :
    matchingSpending p x j - matchingSpending p x i ≤
      α j * (crossValue w x j j - crossValue w x j i) + s j := by
  have hdual := matchingPriceSupport_bundle_bound w x α ξ p s hx hsupport j i
  have hslack := hsupport.2 j
  nlinarith

end FairDivision.FE.Hardness
