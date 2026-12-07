import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedSourceRowMass

/-!
# Copied-good mass count for the source Hall inequality

The manuscript's Hall step begins by observing that the `k|J|`
copies of a source-good set `J` are consumed in full. Later lemmas
partition this mass among allowed original agents, interpolation agents,
and assignments counted by the forbidden-mass bound.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Full column supply on the copies of a source-good set gives exactly
`k|J|` total allocated mass. -/
theorem expandedSourceGoods_totalMass {n k T d : ℕ}
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (hx : IsMatchingFractional x)
    (J : Finset (Fin n)) :
    (∑ g ∈ J, ∑ c : Fin k,
      ∑ a : Fin (expandedAgentCount n k T),
        x a (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c))))) =
      ((J.card * k : ℕ) : ℝ) := by
  simp [hx.2.2, Nat.cast_mul]

end FairDivision.FE.Hardness
