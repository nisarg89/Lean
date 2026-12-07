import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedSourceProjection

/-!
# Price monotonicity under forbidden-edge deletion

The retained source matrix is entrywise below the raw projection.
Nonnegative cutoff prices make its expenditure no larger.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Deleting forbidden source assignments cannot raise one source
agent's cutoff-price expenditure. -/
theorem expandedRetainedSourceMass_price_le_projected {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ) (q : Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (hx : ∀ a g, 0 ≤ x a g)
    (hq : ∀ g, 0 ≤ q g) (i : Fin n) :
    (∑ g : Fin n,
      q g * expandedRetainedSourceMass (d := d) u q x i g) ≤
    ∑ g : Fin n,
      q g * expandedProjectedSourceMass (d := d) x i g := by
  apply Finset.sum_le_sum
  intro g _
  exact mul_le_mul_of_nonneg_left
    (expandedRetainedSourceMass_le_projected (d := d) u q x hx i g)
    (hq g)

end FairDivision.FE.Hardness
