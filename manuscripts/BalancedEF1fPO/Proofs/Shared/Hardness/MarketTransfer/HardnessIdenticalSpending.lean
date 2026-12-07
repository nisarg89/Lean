import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessAdjacentPathSpending

/-!
# Supporting-price spending for identical valuation rows

The manuscript connects each interpolation path to a fixed added
reference agent and compares repeated copies of the same source type.
These comparisons use the zero-increment case of the adjacent spending
bound.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Agents with identical valuation rows spend within the additive envy
error and their two individual dual slacks, after scaling by the maximum
welfare weight. -/
theorem identicalRows_spendingBound {A : ℕ}
    (w x : Fin A → Fin A → ℝ)
    (α ξ p s : Fin A → ℝ) (e αmax : ℝ)
    (hx : IsMatchingFractional x)
    (hEF : AdditiveEF e w x)
    (hsupport : IsMatchingPriceSupport w x α ξ p s)
    (he : 0 ≤ e) (hαnonneg : ∀ i, 0 ≤ α i)
    (hαmax : ∀ i, α i ≤ αmax)
    (i j : Fin A) (hrows : ∀ g, w i g = w j g) :
    |matchingSpending p x j - matchingSpending p x i| ≤
      αmax * e + s i + s j := by
  have hcross : ∀ r, crossValue w x j r = crossValue w x i r := by
    intro r
    unfold crossValue
    apply Finset.sum_congr rfl
    intro g _
    rw [← hrows g]
  have hstep := adjacentSpending_bound_of_rowIncrement w x α ξ p s
    (fun _ => 0) e 0 αmax hx hEF hsupport he hαnonneg hαmax
    i j (by intro r; simp only [hcross r, zero_mul, add_zero])
  simpa using hstep

end FairDivision.FE.Hardness
