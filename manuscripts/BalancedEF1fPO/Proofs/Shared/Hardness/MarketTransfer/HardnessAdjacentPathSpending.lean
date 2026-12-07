import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessInterpolationStep

/-!
# Adjacent spending from a fixed valuation increment

This packages the manuscript's two adjacent envy inequalities with the
normalized common-improvement dual. The only market-specific input is
that the next row adds `h` times one fixed good-set mass to the current
row on every bundle.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- One adjacent edge of any interpolation path satisfies the exact
spending estimate when its valuation increment is `h*q`. -/
theorem adjacentSpending_bound_of_rowIncrement {A : ℕ}
    (w x : Fin A → Fin A → ℝ)
    (α ξ p s : Fin A → ℝ)
    (q : Fin A → ℝ)
    (e h αmax : ℝ)
    (hx : IsMatchingFractional x)
    (hEF : AdditiveEF e w x)
    (hsupport : IsMatchingPriceSupport w x α ξ p s)
    (he : 0 ≤ e)
    (hαnonneg : ∀ i, 0 ≤ α i)
    (hαmax : ∀ i, α i ≤ αmax)
    (cur next : Fin A)
    (hrow : ∀ j,
      crossValue w x next j = crossValue w x cur j + h * q j) :
    |matchingSpending p x next - matchingSpending p x cur| ≤
      αmax * (e + max (h * (q next - q cur)) 0) +
        s cur + s next := by
  let du := crossValue w x cur next - crossValue w x cur cur
  let dq := q next - q cur
  let db := matchingSpending p x next - matchingSpending p x cur
  have henvy0 : du ≤ e := by
    dsimp [du]
    have henvy := hEF cur next
    linarith
  have henvy1 : -e ≤ du + h * dq := by
    have henvy := hEF next cur
    rw [hrow next, hrow cur] at henvy
    dsimp [du, dq]
    linarith
  have hdual0 : α cur * du - s cur ≤ db := by
    simpa only [du, db] using
      matchingSpending_lower_bound w x α ξ p s hx hsupport cur next
  have hdual1 : db ≤ α next * (du + h * dq) + s next := by
    have hdual := matchingSpending_upper_bound w x α ξ p s hx hsupport cur next
    rw [hrow next, hrow cur] at hdual
    dsimp [db, du, dq]
    nlinarith
  exact interpolation_spending_step_abs e (h * dq) du
    (α cur) (α next) αmax (s cur) (s next) db
    he (hαnonneg cur) (hαnonneg next)
    (hαmax cur) (hαmax next)
    (matchingPriceSupport_slack_nonneg w x α ξ p s hx hsupport cur)
    (matchingPriceSupport_slack_nonneg w x α ξ p s hx hsupport next)
    henvy0 henvy1 hdual0 hdual1

end FairDivision.FE.Hardness
