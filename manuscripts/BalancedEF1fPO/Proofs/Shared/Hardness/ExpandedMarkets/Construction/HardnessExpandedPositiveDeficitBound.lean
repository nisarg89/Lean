import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRetainedColumnSum
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedPositiveDeficitCopy
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedForbiddenSubset
import FairDivision.Finite.ExactFairness.SupportedTransportationImbalance

/-!
# The positive-price source deficit is charged to forbidden mass

For each positive-cutoff source good, unit supply on its copied columns
is covered by retained allowed mass and forbidden expanded mass. After
averaging by the replication count, the total positive-price source
column deficit is at most `B/k`.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open FairDivision.Finite
open scoped Classical

/-- One positive-cutoff source column's missing retained mass is
charged to its copied forbidden assignments. -/
theorem expandedPositiveSource_columnShortfall_le_forbiddenCopies
    {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (p : Fin (expandedAgentCount n k T) → ℝ) (ρ : ℝ)
    (hx : IsMatchingFractional x) (hp : ∀ h, 0 ≤ p h)
    (hu : ∀ i g, 0 ≤ u i g)
    (hidentical : ∀ g h,
      (∀ a, expandedSquareValueExplicit (d := d) u a g =
        expandedSquareValueExplicit (d := d) u a h) → p g = p h)
    (c₀ : Fin k) (hk : 0 < k) (g : Fin n)
    (hq : expandedSourceCutoffPrice (d := d) p ρ c₀ g ≠ 0) :
    (k : ℝ) * columnShortfall
      (expandedRetainedSourceMass (d := d) u
        (expandedSourceCutoffPrice (d := d) p ρ c₀) x) g ≤
      ∑ c : Fin k, ∑ a : Fin (expandedAgentCount n k T),
        if IsExpandedForbiddenAssignment (d := d) u p ρ a
          (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c)))) then
          x a (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c))))
        else 0 := by
  classical
  let q := expandedSourceCutoffPrice (d := d) p ρ c₀
  let Y := expandedRetainedSourceMass (d := d) u q x
  let F : Fin k → ℝ := fun c =>
    ∑ a : Fin (expandedAgentCount n k T),
      if IsExpandedForbiddenAssignment (d := d) u p ρ a
        (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c)))) then
        x a (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c))))
      else 0
  have hcopy (c : Fin k) :
      (1 : ℝ) ≤ expandedRetainedCopyMass (d := d) u q x g c + F c := by
    simpa only [q, F, expandedRetainedCopyMass] using
      expandedPositiveCopy_retained_or_forbidden u x p ρ hx hp hu
        hidentical c₀ g c hq
  have hsum :
      (k : ℝ) ≤
        (∑ c : Fin k, expandedRetainedCopyMass (d := d) u q x g c) +
        ∑ c : Fin k, F c := by
    have h : (∑ _c : Fin k, (1 : ℝ)) ≤
        ∑ c : Fin k, (expandedRetainedCopyMass (d := d) u q x g c + F c) := by
      apply Finset.sum_le_sum
      intro c _
      exact hcopy c
    simpa [Finset.sum_add_distrib] using h
  have hret := expandedRetainedSource_columnMass_scaled
    (d := d) u q x hk g
  change (k : ℝ) * (1 - ∑ i : Fin n, Y i g) ≤ ∑ c : Fin k, F c
  change (k : ℝ) * (∑ i : Fin n, Y i g) =
    ∑ c : Fin k, expandedRetainedCopyMass (d := d) u q x g c at hret
  linarith

/-- Across all positive-cutoff source goods, the total missing
retained mass multiplied by the copy count is at most the expanded
forbidden mass. -/
theorem expandedPositiveSource_totalColumnShortfall_le_forbiddenMass
    {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (p : Fin (expandedAgentCount n k T) → ℝ) (ρ : ℝ)
    (hx : IsMatchingFractional x) (hp : ∀ h, 0 ≤ p h)
    (hu : ∀ i g, 0 ≤ u i g)
    (hidentical : ∀ g h,
      (∀ a, expandedSquareValueExplicit (d := d) u a g =
        expandedSquareValueExplicit (d := d) u a h) → p g = p h)
    (c₀ : Fin k) (hk : 0 < k) :
    (k : ℝ) *
      (∑ g ∈ Finset.univ.filter
        (fun g : Fin n =>
          expandedSourceCutoffPrice (d := d) p ρ c₀ g ≠ 0),
        columnShortfall
          (expandedRetainedSourceMass (d := d) u
            (expandedSourceCutoffPrice (d := d) p ρ c₀) x) g) ≤
      expandedForbiddenMass (d := d) u x p ρ := by
  let J : Finset (Fin n) := Finset.univ.filter
    (fun g => expandedSourceCutoffPrice (d := d) p ρ c₀ g ≠ 0)
  have hsum :
      (k : ℝ) *
        (∑ g ∈ J, columnShortfall
          (expandedRetainedSourceMass (d := d) u
            (expandedSourceCutoffPrice (d := d) p ρ c₀) x) g) ≤
      (∑ g ∈ J, ∑ c : Fin k,
        ∑ a : Fin (expandedAgentCount n k T),
          if IsExpandedForbiddenAssignment (d := d) u p ρ a
            (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c)))) then
            x a (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c))))
          else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro g hg
    have hq : expandedSourceCutoffPrice (d := d) p ρ c₀ g ≠ 0 := by
      simpa [J] using hg
    exact expandedPositiveSource_columnShortfall_le_forbiddenCopies
      u x p ρ hx hp hu hidentical c₀ hk g hq
  have hsubset := expandedForbiddenCopiedSubset_le
    (d := d) u x p ρ hx J
  exact hsum.trans hsubset

end FairDivision.FE.Hardness
