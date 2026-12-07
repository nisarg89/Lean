import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessSourceBudgetCorrection
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessSourceRecoveryBoundsCore
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessSourceUtilityCorrection
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedPositiveDeficitBound
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedHallMatching
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedSourceRowMass

/-!
# Quantitative source recovery with price and utility bounds

The expanded Hall matching and the positive-price deficit estimate
feed the two column-filling stages and the support-preserving row
correction. The resulting mathematical source matrix has the
manuscript's expenditure and utility-loss estimates. Bounding the
retained projection's own expenditure is handled separately.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open FairDivision.Finite

/-- The source completion produced by the expanded market, with the
additional bounds needed for restricted-HZ expenditure and utility.
This is a mathematical existence theorem; polynomial-time rational
construction remains a separate obligation. -/
theorem exists_expandedSourceRecoveryBounds {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (p : Fin (expandedAgentCount n k T) → ℝ) (ρ M : ℝ)
    (hx : IsMatchingFractional x) (hp : ∀ h, 0 ≤ p h)
    (hu0 : ∀ i g, 0 ≤ u i g) (hu1 : ∀ i g, u i g ≤ 1)
    (hidentical : ∀ g h,
      (∀ a, expandedSquareValueExplicit (d := d) u a g =
        expandedSquareValueExplicit (d := d) u a h) → p g = p h)
    (c₀ : Fin k) (hk : 0 < k)
    (hgap : (interpolationCount n T : ℝ) +
      expandedForbiddenMass (d := d) u x p ρ < k)
    (hM : 0 ≤ M)
    (hqM : ∀ g,
      expandedSourceCutoffPrice (d := d) p ρ c₀ g ≤ M) :
    ∃ Yfull Z : Fin n → Fin n → ℝ,
      IsColumnStochastic Yfull ∧
      SupportedOn (fun i g =>
        expandedSourceCutoffPrice (d := d) p ρ c₀ g = 0 ∨
          0 < u i g) Yfull ∧
      (∀ i g, expandedRetainedSourceMass (d := d) u
        (expandedSourceCutoffPrice (d := d) p ρ c₀) x i g ≤
          Yfull i g) ∧
      IsColumnStochastic Z ∧
      SupportedOn (fun i g =>
        expandedSourceCutoffPrice (d := d) p ρ c₀ g = 0 ∨
          0 < u i g) Z ∧
      (∀ i, rowMass Z i = 1) ∧
      (∑ i : Fin n, ∑ g : Fin n, |Z i g - Yfull i g|) ≤
        2 * n * (((interpolationCount n T : ℝ) +
          expandedForbiddenMass (d := d) u x p ρ) / k) ∧
      (∀ i, (∑ g : Fin n,
          expandedSourceCutoffPrice (d := d) p ρ c₀ g * Z i g) ≤
        (∑ g : Fin n,
          expandedSourceCutoffPrice (d := d) p ρ c₀ g *
            expandedRetainedSourceMass (d := d) u
              (expandedSourceCutoffPrice (d := d) p ρ c₀) x i g) +
        M * (∑ g ∈ Finset.univ.filter (fun g : Fin n =>
          expandedSourceCutoffPrice (d := d) p ρ c₀ g ≠ 0),
            columnShortfall (expandedRetainedSourceMass (d := d) u
              (expandedSourceCutoffPrice (d := d) p ρ c₀) x) g) +
        M * (2 * n * (((interpolationCount n T : ℝ) +
          expandedForbiddenMass (d := d) u x p ρ) / k))) ∧
      (∀ i, (∑ g : Fin n,
          u i g * expandedRetainedSourceMass (d := d) u
            (expandedSourceCutoffPrice (d := d) p ρ c₀) x i g) ≤
        (∑ g : Fin n, u i g * Z i g) +
          2 * n * (((interpolationCount n T : ℝ) +
            expandedForbiddenMass (d := d) u x p ρ) / k)) := by
  classical
  let q : Fin n → ℝ := expandedSourceCutoffPrice (d := d) p ρ c₀
  let Y : Fin n → Fin n → ℝ :=
    expandedRetainedSourceMass (d := d) u q x
  let B : ℝ := expandedForbiddenMass (d := d) u x p ρ
  let E : ℝ := ((interpolationCount n T : ℝ) + B) / k
  let R : ℝ := ∑ i : Fin n, rowSurplus Y i
  let D : ℝ := ∑ g ∈ Finset.univ.filter (fun g : Fin n => q g ≠ 0),
    columnShortfall Y g
  have hkreal : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  obtain ⟨f, hfInjective, hfAllowed⟩ :=
    expandedSource_allowedMatching_of_forbiddenMassGap
      u x p ρ hx hp hu0 hidentical c₀ hkreal hgap
  have hYnonneg : ∀ i g, 0 ≤ Y i g := by
    intro i g
    exact expandedRetainedSourceMass_nonneg (d := d) u q x hx.1 i g
  have hYcol : ∀ g, (∑ i : Fin n, Y i g) ≤ 1 := by
    intro g
    exact expandedRetainedSourceMass_column_le_one (d := d) u q x hx hk g
  have hYsupport : SupportedOn (fun i g => q g = 0 ∨ 0 < u i g) Y := by
    intro i g hy
    by_contra hnot
    have hq : q g ≠ 0 := fun h => hnot (Or.inl h)
    have hvalue : ¬ 0 < u i g := fun h => hnot (Or.inr h)
    exact hy (expandedRetainedSourceMass_zero_of_forbidden
      (d := d) u q x i g hq hvalue)
  have hq0 : ∀ g, 0 ≤ q g :=
    fun g => expandedSourceCutoffPrice_nonneg p ρ hp c₀ g
  have hrow : (∑ i, rowSurplus Y i) ≤ (interpolationCount n T : ℝ) / k :=
    expandedRetainedSourceMass_total_rowSurplus_le (d := d) u q x hx hk
  have hshort : (k : ℝ) * D ≤ B :=
    expandedPositiveSource_totalColumnShortfall_le_forbiddenMass u x p ρ hx hp hu0 hidentical c₀ hk
  have hshort' : D ≤ B / k :=
    (le_div_iff₀ hkreal).mpr (by simpa only [mul_comm] using hshort)
  have hRecovery := exists_sourceRecoveryBounds_of_estimates u Y q f M
    ((interpolationCount n T : ℝ) / k) (B / k) hu0 hu1 hYnonneg hYcol hYsupport
    hfInjective hfAllowed hq0 hqM hM hrow hshort'
  simpa only [← add_div] using hRecovery

end FairDivision.FE.Hardness
