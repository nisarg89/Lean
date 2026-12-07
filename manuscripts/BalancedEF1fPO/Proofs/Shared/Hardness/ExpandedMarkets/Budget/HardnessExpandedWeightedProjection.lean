import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedSourceProjection

/-!
# Weighted source projection identity

The source projection is the average of all original-copy holdings and
all interpolation holdings of copied source goods. This finite-sum
identity is shared by the expenditure and utility recovery estimates.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Exact weighted averaging identity for the raw source projection. -/
theorem expandedProjectedSourceMass_weighted_eq {n k T d : ℕ}
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (w : Fin n → ℝ) (i : Fin n) :
    (∑ g : Fin n,
      w g * expandedProjectedSourceMass (d := d) x i g) =
    ((∑ a : Fin k, ∑ g : Fin n, ∑ c : Fin k,
        w g * x (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a))))
          (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c))))) +
     (∑ t : Fin (2 * T - 1), ∑ g : Fin n, ∑ c : Fin k,
        w g * x (expandedAgentCode n k T (Sum.inr (i, t)))
          (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c)))))) /
      (k : ℝ) := by
  exact CopyProjection.projected_weighted_eq
    (fun i a g c => x (expandedAgentCode n k T (.inl (.inl (i, a))))
      (expandedGoodCode n k T d (.inl (.inl (g, c)))))
    (fun i t g c => x (expandedAgentCode n k T (.inr (i, t)))
      (expandedGoodCode n k T d (.inl (.inl (g, c))))) w i

end FairDivision.FE.Hardness
