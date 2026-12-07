import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessInterpolationStep

/-!
# Changed-good mass cannot fall too quickly

The manuscript's bounded-positive-variation argument uses only the two
envy comparisons between adjacent interpolation agents. This generic
lemma packages their consequence for a fixed row increment `h*q`.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Under additive envy and a positive valuation step, the changed-good
mass drops by at most `2e/h` across one adjacent edge. -/
theorem adjacentMass_drop_bound_of_rowIncrement {A : ℕ}
    (w x : Fin A → Fin A → ℝ)
    (q : Fin A → ℝ) (e h : ℝ)
    (hEF : AdditiveEF e w x) (hh : 0 < h)
    (cur next : Fin A)
    (hrow : ∀ j,
      crossValue w x next j = crossValue w x cur j + h * q j) :
    (-2 * e) / h ≤ q next - q cur := by
  let du := crossValue w x cur next - crossValue w x cur cur
  have henvy0 : du ≤ e := by
    dsimp [du]
    have henvy := hEF cur next
    linarith
  have henvy1 : -e ≤ du + h * (q next - q cur) := by
    have henvy := hEF next cur
    rw [hrow next, hrow cur] at henvy
    dsimp [du]
    linarith
  exact interpolation_mass_drop_bound e h du (q next - q cur)
    hh henvy0 henvy1

end FairDivision.FE.Hardness
