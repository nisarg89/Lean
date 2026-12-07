import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedPopulations
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedSourceProjection

/-!
# Utility of an original agent copy in the expanded market

An original copy values only copied source goods and the universally
desirable goods. The former is its source utility, while the latter is
its universal-good mass. This is the algebraic decomposition used in
the restricted-HZ recovery before averaging the `k` copies.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Exact own-bundle utility decomposition for an original agent copy.
The balancing goods have zero utility. -/
theorem expandedOriginalCopy_utility_decomposition {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (i : Fin n) (a : Fin k) :
    crossValue (expandedSquareValueExplicit (d := d) u) x
      (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a))))
      (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))) =
      (∑ g : Fin n, ∑ c : Fin k,
        x (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a))))
          (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c)))) *
          u i g) +
      (∑ h : Fin (universalGoodCount n k d),
        x (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a))))
          (expandedGoodCode n k T d (Sum.inl (Sum.inr h)))) := by
  classical
  let b := expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))
  let code := expandedGoodCode n k T d
  calc
    crossValue (expandedSquareValueExplicit (d := d) u) x b b =
      ∑ z : ExpandedGood n k T d,
        x b (code z) * expandedValue u (Sum.inl (Sum.inl (i, a))) z := by
          unfold crossValue
          rw [← Equiv.sum_comp code]
          simp [expandedSquareValueExplicit, b, code]
    _ = _ := by
      simp [Fintype.sum_sum_type, Fintype.sum_prod_type,
        expandedValue, b, code]

/-- The universal-good coordinate sum equals the named bundle mass. -/
theorem expandedOriginalCopy_universal_sum_eq_bundleMass {n k T d : ℕ}
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (i : Fin n) (a : Fin k) :
    (∑ h : Fin (universalGoodCount n k d),
      x (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a))))
        (expandedGoodCode n k T d (Sum.inl (Sum.inr h)))) =
    bundleMass x (expandedUniversalSet n k T d)
      (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))) := by
  classical
  unfold bundleMass expandedUniversalSet
  rw [Finset.sum_image]
  intro g₁ _ g₂ _ h
  simpa using (expandedGoodCode n k T d).injective h

end FairDivision.FE.Hardness
