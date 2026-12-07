import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedSourceProjection

/-!
# Source utility is unchanged by forbidden-edge deletion

The retained source projection discards an entry only when its source
price is positive and its source utility is zero. For nonnegative source
utilities, this deletion has exactly zero utility cost.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Deleting forbidden source assignments preserves the source agent's
own utility exactly. -/
theorem expandedRetainedSourceMass_utility_eq_projected {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ) (q : Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (hu0 : ∀ i g, 0 ≤ u i g)
    (i : Fin n) :
    (∑ g : Fin n,
      u i g * expandedRetainedSourceMass (d := d) u q x i g) =
    ∑ g : Fin n,
      u i g * expandedProjectedSourceMass (d := d) x i g := by
  exact CopyProjection.retained_utility_eq u q
    (expandedProjectedSourceMass (d := d) x) hu0 i

end FairDivision.FE.Hardness
