import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedWeightedProjection

/-!
# Averaging original-copy utility into the source projection

The source projection contains every original-copy holding and also
nonnegative interpolation holdings. With nonnegative source values,
its utility dominates the average original-copy utility on copied
goods.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The raw source projection dominates the average copied-good
utility of the `k` original copies of source agent `i`. -/
theorem expandedProjectedSourceMass_copiedUtility_le {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (hu0 : ∀ i g, 0 ≤ u i g)
    (hx0 : ∀ a g, 0 ≤ x a g)
    (hk : 0 < k) (i : Fin n) :
    (∑ a : Fin k, ∑ g : Fin n, ∑ c : Fin k,
      x (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a))))
        (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c)))) *
        u i g) /
      (k : ℝ) ≤
    ∑ g : Fin n,
      u i g * expandedProjectedSourceMass (d := d) x i g := by
  exact CopyProjection.copiedUtility_le_projected
    (fun i a g c => x (expandedAgentCode n k T (.inl (.inl (i, a))))
      (expandedGoodCode n k T d (.inl (.inl (g, c)))))
    (fun i t g c => x (expandedAgentCode n k T (.inr (i, t)))
      (expandedGoodCode n k T d (.inl (.inl (g, c))))) (u i) (hu0 i)
    (fun i t g c => hx0 _ _) i

end FairDivision.FE.Hardness
