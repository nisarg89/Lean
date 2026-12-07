import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedForbiddenSource
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessCopyRetainedColumnCore

/-!
# Positive-price copied-column deficit

Every unit of a positive-price copied original good is either retained
by a source-type original or interpolation agent on an allowed edge, or
charged to the expanded forbidden-assignment mass. Reference holdings
are always in the forbidden account.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open scoped Classical

/-- For one positive-cutoff copied good, retained original and
interpolation mass plus forbidden mass covers the full unit supply. -/
theorem expandedPositiveCopy_retained_or_forbidden {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (p : Fin (expandedAgentCount n k T) → ℝ) (ρ : ℝ)
    (hx : IsMatchingFractional x) (hp : ∀ h, 0 ≤ p h)
    (hu : ∀ i g, 0 ≤ u i g)
    (hidentical : ∀ g h,
      (∀ a, expandedSquareValueExplicit (d := d) u a g =
        expandedSquareValueExplicit (d := d) u a h) → p g = p h)
    (c₀ : Fin k) (g : Fin n) (c : Fin k)
    (hq : expandedSourceCutoffPrice (d := d) p ρ c₀ g ≠ 0) :
    (1 : ℝ) ≤
      (∑ i : Fin n, ∑ a : Fin k,
        if expandedSourceCutoffPrice (d := d) p ρ c₀ g = 0 ∨
            0 < u i g then
          x (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a))))
            (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c))))
        else 0) +
      (∑ i : Fin n, ∑ t : Fin (2 * T - 1),
        if expandedSourceCutoffPrice (d := d) p ρ c₀ g = 0 ∨
            0 < u i g then
          x (expandedAgentCode n k T (Sum.inr (i, t)))
            (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c))))
        else 0) +
      (∑ a : Fin (expandedAgentCount n k T),
        if IsExpandedForbiddenAssignment (d := d) u p ρ a
          (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c)))) then
          x a (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c))))
        else 0) := by
  classical
  convert CopyProjection.retained_or_forbidden (expandedAgentCode n k T)
    (fun a => x a (expandedGoodCode n k T d (.inl (.inl (g, c)))))
    (fun a => hx.1 _ _) (hx.2.2 _)
    (fun i => expandedSourceCutoffPrice (d := d) p ρ c₀ g = 0 ∨ 0 < u i g)
    (fun a => IsExpandedForbiddenAssignment (d := d) u p ρ a
      (expandedGoodCode n k T d (.inl (.inl (g, c))))) ?_ ?_ ?_
  · intro i a hi
    have hZero : u i g = 0 :=
      le_antisymm (not_lt.mp (fun h => hi (Or.inr h))) (hu i g)
    exact expandedOriginalSource_forbidden u p ρ hp hidentical c₀ i g a c hq hZero
  · intro i a
    exact expandedReferenceSource_forbidden u p ρ hp hidentical c₀ i g a c hq
  · intro i t hi
    have hZero : u i g = 0 :=
      le_antisymm (not_lt.mp (fun h => hi (Or.inr h))) (hu i g)
    exact expandedInterpolationSource_forbidden u p ρ hp hidentical c₀ i g t c hq hZero

end FairDivision.FE.Hardness
