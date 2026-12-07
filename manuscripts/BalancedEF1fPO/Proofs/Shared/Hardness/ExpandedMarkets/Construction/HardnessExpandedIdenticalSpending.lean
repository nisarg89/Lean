import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessIdenticalSpending
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedCoding

/-!
# Spending comparisons between repeated expanded-market rows

All added reference agents have the same valuation, and copies of a
fixed source agent have the same valuation. The generic same-row
spending estimate can therefore be applied to the concrete expanded
market without an abstract row-equality premise.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Two added reference agents have identical rows in the explicit
square-index table. -/
theorem expandedReferenceRows_identical {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (i j : Fin n) (a b : Fin k)
    (g : Fin (expandedAgentCount n k T)) :
    expandedSquareValueExplicit (d := d) u
      (expandedAgentCode n k T (Sum.inl (Sum.inr (i, a)))) g =
    expandedSquareValueExplicit (d := d) u
      (expandedAgentCode n k T (Sum.inl (Sum.inr (j, b)))) g := by
  unfold expandedSquareValueExplicit
  simp only [Equiv.symm_apply_apply]
  exact expandedValue_references_identical u i j a b
    ((expandedGoodCode n k T d).symm g)

/-- Two copies of a source agent have identical rows in the explicit
square-index table. -/
theorem expandedOriginalCopyRows_identical {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (i : Fin n) (a b : Fin k)
    (g : Fin (expandedAgentCount n k T)) :
    expandedSquareValueExplicit (d := d) u
      (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))) g =
    expandedSquareValueExplicit (d := d) u
      (expandedAgentCode n k T (Sum.inl (Sum.inl (i, b)))) g := by
  unfold expandedSquareValueExplicit
  simp only [Equiv.symm_apply_apply]
  exact expandedValue_originalCopies_identical u i a b
    ((expandedGoodCode n k T d).symm g)

/-- Spending of any two added reference agents differs by at most the
envy error and their two individual dual slacks. -/
theorem expandedReferences_spendingBound {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (α ξ p s : Fin (expandedAgentCount n k T) → ℝ)
    (e αmax : ℝ)
    (hx : IsMatchingFractional x)
    (hEF : AdditiveEF e (expandedSquareValueExplicit (d := d) u) x)
    (hsupport : IsMatchingPriceSupport
      (expandedSquareValueExplicit (d := d) u) x α ξ p s)
    (he : 0 ≤ e) (hαnonneg : ∀ i, 0 ≤ α i)
    (hαmax : ∀ i, α i ≤ αmax)
    (i j : Fin n) (a b : Fin k) :
    |matchingSpending p x
        (expandedAgentCode n k T (Sum.inl (Sum.inr (j, b)))) -
      matchingSpending p x
        (expandedAgentCode n k T (Sum.inl (Sum.inr (i, a))))| ≤
      αmax * e +
        s (expandedAgentCode n k T (Sum.inl (Sum.inr (i, a)))) +
        s (expandedAgentCode n k T (Sum.inl (Sum.inr (j, b)))) := by
  exact identicalRows_spendingBound
    (expandedSquareValueExplicit (d := d) u) x α ξ p s e αmax
    hx hEF hsupport he hαnonneg hαmax
    _ _ (expandedReferenceRows_identical u i j a b)

end FairDivision.FE.Hardness
