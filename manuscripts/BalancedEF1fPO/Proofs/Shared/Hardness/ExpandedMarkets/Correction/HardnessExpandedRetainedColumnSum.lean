import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedSourceProjection
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessCopyRetainedColumnCore

/-!
# Exact copy-to-source retained-column accounting

The retained source column is the average over copied original-good
columns of the allowed original-copy and interpolation holdings.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open scoped Classical

/-- The allowed original and interpolation mass on one copied source
good, before dividing by the replication count. -/
noncomputable def expandedRetainedCopyMass {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ) (q : Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (g : Fin n) (c : Fin k) : ℝ :=
  (∑ i : Fin n, ∑ a : Fin k,
    if q g = 0 ∨ 0 < u i g then
      x (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a))))
        (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c))))
    else 0) +
  (∑ i : Fin n, ∑ t : Fin (2 * T - 1),
    if q g = 0 ∨ 0 < u i g then
      x (expandedAgentCode n k T (Sum.inr (i, t)))
        (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c))))
    else 0)

/-- Multiplying the source retained column by the number of copies
recovers exactly the sum of allowed holdings on copied goods. -/
theorem expandedRetainedSource_columnMass_scaled {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ) (q : Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (hk : 0 < k) (g : Fin n) :
    (k : ℝ) *
      (∑ i : Fin n,
        expandedRetainedSourceMass (d := d) u q x i g) =
      ∑ c : Fin k, expandedRetainedCopyMass (d := d) u q x g c := by
  exact CopyProjection.retained_columnMass_scaled
    (fun i a g c => x (expandedAgentCode n k T (.inl (.inl (i, a))))
      (expandedGoodCode n k T d (.inl (.inl (g, c)))))
    (fun i t g c => x (expandedAgentCode n k T (.inr (i, t)))
      (expandedGoodCode n k T d (.inl (.inl (g, c))))) u q hk g

end FairDivision.FE.Hardness
