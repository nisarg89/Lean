import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedHallPartition
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessCopyHallAccountsCore

/-!
# Summing the copied-column Hall partition

For a set of positive-price source goods, this sums the pointwise
three-account inequality and applies the checked population capacities.
The final forbidden-mass restriction and integer Hall conclusion are
separate steps.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open scoped Classical

/-- The manuscript's copied-good count, with the forbidden account still
restricted to the copied columns in `J`. -/
theorem expandedPositiveCopies_mass_le_populations {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (p : Fin (expandedAgentCount n k T) → ℝ) (ρ : ℝ)
    (hx : IsMatchingFractional x) (hp : ∀ h, 0 ≤ p h)
    (hu : ∀ i g, 0 ≤ u i g)
    (hidentical : ∀ g h,
      (∀ a, expandedSquareValueExplicit (d := d) u a g =
        expandedSquareValueExplicit (d := d) u a h) → p g = p h)
    (c₀ : Fin k) (J N : Finset (Fin n))
    (hq : ∀ g ∈ J,
      expandedSourceCutoffPrice (d := d) p ρ c₀ g ≠ 0)
    (hneighbor : ∀ g ∈ J, ∀ i, 0 < u i g → i ∈ N) :
    (((J.card * k : ℕ) : ℝ)) ≤
      (((N.card * k : ℕ) : ℝ)) +
      (interpolationCount n T : ℝ) +
      (∑ g ∈ J, ∑ c : Fin k,
        ∑ a : Fin (expandedAgentCount n k T),
          if IsExpandedForbiddenAssignment (d := d) u p ρ a
            (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c)))) then
            x a (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c))))
          else 0) := by
  classical
  simpa only [Nat.cast_mul] using CopyProjection.copiedAccounts_mass_le J
    (fun g c => ∑ i ∈ N, ∑ a : Fin k,
      x (expandedAgentCode n k T (.inl (.inl (i, a))))
        (expandedGoodCode n k T d (.inl (.inl (g, c)))))
    (fun g c => ∑ i : Fin n, ∑ t : Fin (2 * T - 1),
      x (expandedAgentCode n k T (.inr (i, t)))
        (expandedGoodCode n k T d (.inl (.inl (g, c)))))
    (fun g c => ∑ a : Fin (expandedAgentCount n k T),
      if IsExpandedForbiddenAssignment (d := d) u p ρ a
        (expandedGoodCode n k T d (.inl (.inl (g, c)))) then
        x a (expandedGoodCode n k T d (.inl (.inl (g, c)))) else 0)
    ((N.card * k : ℕ) : ℝ) (interpolationCount n T : ℝ) _
    (by
      intro g hg c
      rw [← CopyProjection.allowedPopulation_sum]
      exact expandedPositiveCopy_column_partition u x p ρ hx hp hu hidentical c₀ N g c
        (hq g hg) (hneighbor g hg))
    (expandedOriginalPopulation_mass_le (d := d) x hx J N)
    (expandedInterpolationPopulation_mass_le (d := d) x hx J) (le_refl _)

end FairDivision.FE.Hardness
