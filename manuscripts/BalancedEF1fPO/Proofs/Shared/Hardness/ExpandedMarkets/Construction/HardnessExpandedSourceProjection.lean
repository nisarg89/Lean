import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedForbiddenMass
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessAllowedMatching
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessCopyProjectionCore

/-!
# Projecting the expanded allocation to source types

For each source agent type `i` and good type `g`, sum the original-good
copies held by her `k` original agents and all her interpolation agents,
then divide by `k`. The manuscript retains only edges allowed by the
cutoff source prices. Subsequent modules will prove the column, row,
and expenditure bounds for this projected matrix.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The source-type quantity before deleting forbidden assignments.
The interpolation agents are charged to their source endpoint. -/
noncomputable def expandedProjectedSourceMass {n k T d : ℕ}
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (i : Fin n) (g : Fin n) : ℝ :=
  (∑ c : Fin k,
    ((∑ a : Fin k,
      x (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a))))
        (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c))))) +
     (∑ t : Fin (2 * T - 1),
      x (expandedAgentCode n k T (Sum.inr (i, t)))
        (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c))))))) /
      (k : ℝ)

/-- Projected quantities are nonnegative for a nonnegative expanded
allocation. -/
theorem expandedProjectedSourceMass_nonneg {n k T d : ℕ}
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (hx : ∀ a g, 0 ≤ x a g)
    (i g : Fin n) :
    0 ≤ expandedProjectedSourceMass (d := d) x i g := by
  exact CopyProjection.projected_nonneg (fun i a g c => x (expandedAgentCode n k T (.inl (.inl (i, a))))
      (expandedGoodCode n k T d (.inl (.inl (g, c))))) (fun i t g c => x (expandedAgentCode n k T (.inr (i, t)))
      (expandedGoodCode n k T d (.inl (.inl (g, c)))))
    (fun i a g c => hx _ _) (fun i t g c => hx _ _) i g

/-- At one copied original good, the original and interpolation
populations together consume at most its unit supply. -/
theorem expandedOriginalAndInterpolation_column_le_one {n k T d : ℕ}
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (hx : IsMatchingFractional x)
    (g : Fin n) (c : Fin k) :
    (∑ i : Fin n, ∑ a : Fin k,
      x (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a))))
        (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c))))) +
    (∑ i : Fin n, ∑ t : Fin (2 * T - 1),
      x (expandedAgentCode n k T (Sum.inr (i, t)))
        (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c))))) ≤ 1 := by
  exact CopyProjection.nonreference_column_le_one (expandedAgentCode n k T)
    (fun a => x a (expandedGoodCode n k T d (.inl (.inl (g, c)))))
    (fun a => hx.1 _ _) (hx.2.2 _)

/-- Averaging over the `k` copied columns gives at most one unit of
each original-good type to the projected source market. -/
theorem expandedProjectedSourceMass_column_le_one {n k T d : ℕ}
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (hx : IsMatchingFractional x) (hk : 0 < k)
    (g : Fin n) :
    (∑ i : Fin n, expandedProjectedSourceMass (d := d) x i g) ≤ 1 := by
  exact CopyProjection.projected_column_le_one (fun i a g c => x (expandedAgentCode n k T (.inl (.inl (i, a))))
      (expandedGoodCode n k T d (.inl (.inl (g, c))))) (fun i t g c => x (expandedAgentCode n k T (.inr (i, t)))
      (expandedGoodCode n k T d (.inl (.inl (g, c))))) hk
    (fun g c => expandedOriginalAndInterpolation_column_le_one x hx g c) g

/-- After price thresholding, only source pairs on the allowed-edge
graph are retained. -/
noncomputable def expandedRetainedSourceMass {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ) (q : Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (i g : Fin n) : ℝ := by
  classical
  exact if q g = 0 ∨ 0 < u i g then
    expandedProjectedSourceMass (d := d) x i g else 0

/-- The retained projection has nonnegative entries. -/
theorem expandedRetainedSourceMass_nonneg {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ) (q : Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (hx : ∀ a g, 0 ≤ x a g)
    (i g : Fin n) :
    0 ≤ expandedRetainedSourceMass (d := d) u q x i g := by
  exact CopyProjection.retained_nonneg u q (expandedProjectedSourceMass (d := d) x)
    (fun i g => expandedProjectedSourceMass_nonneg (d := d) x hx i g) i g

/-- Filtering forbidden pairs cannot increase a projected
entry. -/
theorem expandedRetainedSourceMass_le_projected {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ) (q : Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (hx : ∀ a g, 0 ≤ x a g)
    (i g : Fin n) :
    expandedRetainedSourceMass (d := d) u q x i g ≤
      expandedProjectedSourceMass (d := d) x i g := by
  exact CopyProjection.retained_le u q (expandedProjectedSourceMass (d := d) x)
    (fun i g => expandedProjectedSourceMass_nonneg (d := d) x hx i g) i g

/-- The retained source matrix remains column-substochastic. -/
theorem expandedRetainedSourceMass_column_le_one {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ) (q : Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (hx : IsMatchingFractional x) (hk : 0 < k)
    (g : Fin n) :
    (∑ i : Fin n, expandedRetainedSourceMass (d := d) u q x i g) ≤ 1 := by
  exact CopyProjection.retained_column_le_one u q (expandedProjectedSourceMass (d := d) x)
    (fun i g => expandedProjectedSourceMass_nonneg (d := d) x hx.1 i g)
    (fun g => expandedProjectedSourceMass_column_le_one (d := d) x hx hk g) g

/-- Every pair excluded by the source allowed-edge relation receives
zero mass in the retained matrix. -/
theorem expandedRetainedSourceMass_zero_of_forbidden {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ) (q : Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (i g : Fin n) (hq : q g ≠ 0) (hu : ¬ 0 < u i g) :
    expandedRetainedSourceMass (d := d) u q x i g = 0 := by
  exact CopyProjection.retained_zero_of_forbidden u q
    (expandedProjectedSourceMass (d := d) x) i g hq hu

end FairDivision.FE.Hardness
