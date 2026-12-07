import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalProjectionBudget
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceTwoLPPaperBudget
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedHallMatching
import Mathlib.Tactic

/-!
# Actual rational two-LP source recovery from the copied market

The FE paper's forbidden-mass gap gives an allowed matching.  That
matching proves feasibility of the two exact rational LPs, whose parsed
solver words produce a supported, doubly stochastic source allocation.
The source projection and the quantitative transport bound are those in
the manuscript.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open FairDivision.Finite
open RationalPathMove
open RationalColumnFill
open SourceColumnLP
open SourceTwoLP
open SupportCorrectionLP

/-- The actual two-LP answer map returns a rational source allocation
with the manuscript's projection and correction guarantees. -/
theorem exists_expandedSupportedSourceTwoLP
    {n k T d : ℕ}
    (u : Fin n → Fin n → ℚ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℚ)
    (p : Fin (expandedAgentCount n k T) → ℚ)
    (ρ M : ℚ)
    (hx : IsMatchingFractional
      (fun a g => (x a g : ℝ)))
    (hp : ∀ h, 0 ≤ (p h : ℝ))
    (hu0 : ∀ i g, 0 ≤ (u i g : ℝ))
    (hu1 : ∀ i g, (u i g : ℝ) ≤ 1)
    (hidentical : ∀ g h,
      (∀ a, expandedSquareValueExplicit (d := d)
        (fun i j => (u i j : ℝ)) a g =
        expandedSquareValueExplicit (d := d)
          (fun i j => (u i j : ℝ)) a h) →
      (p g : ℝ) = (p h : ℝ))
    (c₀ : Fin k) (hk : 0 < k)
    (hq0 : ∀ g,
      0 ≤ expandedSourceCutoffPriceRat (d := d) p ρ c₀ g)
    (hqM : ∀ g,
      expandedSourceCutoffPriceRat (d := d) p ρ c₀ g ≤ M)
    (hM : 0 ≤ M)
    (hgap : (interpolationCount n T : ℝ) +
      expandedForbiddenMass (d := d)
        (fun i g => (u i g : ℝ))
        (fun a g => (x a g : ℝ))
        (fun h => (p h : ℝ)) (ρ : ℝ) < k) :
    let q := expandedSourceCutoffPriceRat (d := d) p ρ c₀
    let Y := expandedRetainedSourceMassRat (d := d) u q x
    let E : ℝ :=
      ((interpolationCount n T : ℝ) +
        expandedForbiddenMass (d := d)
          (fun i g => (u i g : ℝ))
          (fun a g => (x a g : ℝ))
          (fun h => (p h : ℝ)) (ρ : ℝ)) /
        (k : ℝ)
    ∃ F Z : Fin n → Fin n → ℚ,
      solveColumn? (sourceAllowedBool u q) Y q M = some F ∧
      solveCorrection? (sourceAllowedBool u q) F
        (correctionBudget F) = some Z ∧
      IsColumnStochasticRat F ∧
      IsColumnStochasticRat Z ∧
      SupportedOnRat
        (fun i g => q g = 0 ∨ 0 < u i g) Z ∧
      (∀ i, rowMassRat Z i = 1) ∧
      (∀ i g, Y i g ≤ F i g) ∧
      (∑ i : Fin n, ∑ g : Fin n,
        |(Z i g : ℝ) - (F i g : ℝ)|) ≤
          (2 * n : ℝ) * E ∧
      (∀ i, (∑ g : Fin n,
          (q g : ℝ) * (Z i g : ℝ)) ≤
        (∑ g : Fin n,
          (q g : ℝ) * (Y i g : ℝ)) +
          (M : ℝ) * (selectedDeficit Y q : ℝ) +
          (M : ℝ) * ((2 * n : ℝ) * E)) ∧
      (∀ i, (∑ g : Fin n,
          (u i g : ℝ) * (Y i g : ℝ)) ≤
        (∑ g : Fin n,
          (u i g : ℝ) * (Z i g : ℝ)) +
          (2 * n : ℝ) * E) := by
  classical
  let ur : Fin n → Fin n → ℝ := fun i g => (u i g : ℝ)
  let xr : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ :=
    fun a g => (x a g : ℝ)
  let pr : Fin (expandedAgentCount n k T) → ℝ :=
    fun h => (p h : ℝ)
  let q : Fin n → ℚ :=
    expandedSourceCutoffPriceRat (d := d) p ρ c₀
  let Y : Fin n → Fin n → ℚ :=
    expandedRetainedSourceMassRat (d := d) u q x
  let E : ℝ :=
    ((interpolationCount n T : ℝ) +
      expandedForbiddenMass (d := d) ur xr pr (ρ : ℝ)) /
      (k : ℝ)
  obtain ⟨hYnonneg, hYcol, hYsupport,
    hbudgetRaw⟩ :=
    expandedRetainedSourceMassRat_budget u x p ρ
      hx hp hu0 hidentical c₀ hk
  have hbudget :
      (∑ i : Fin n,
        rowSurplus
          (fun a g => (Y a g : ℝ)) i) +
      (∑ g ∈ Finset.univ.filter
          (fun g : Fin n => q g ≠ 0),
        columnShortfall
          (fun a h => (Y a h : ℝ)) g) ≤ E := by
    rw [← surplusBudget_cast]
    exact hbudgetRaw
  obtain ⟨f, hfInjective, hfAllowedReal⟩ :=
    expandedSource_allowedMatching_of_forbiddenMassGap
      ur xr pr (ρ : ℝ) hx hp hu0 hidentical
      c₀ (Nat.cast_pos.mpr hk) hgap
  have hqcast :
      (fun g => (q g : ℝ)) =
        expandedSourceCutoffPrice (d := d)
          pr (ρ : ℝ) c₀ := by
    funext g
    exact expandedSourceCutoffPriceRat_cast
      (d := d) p ρ c₀ g
  have hfAllowed : ∀ g,
      q g = 0 ∨ 0 < u (f g) g := by
    intro g
    have h := hfAllowedReal g
    rw [← hqcast] at h
    rcases h with hz | hv
    · change (q g : ℝ) = 0 at hz
      exact Or.inl (by exact_mod_cast hz)
    · change 0 < (u (f g) g : ℝ) at hv
      exact Or.inr (by exact_mod_cast hv)
  have hu0q : ∀ i g, 0 ≤ u i g := by
    intro i g
    exact_mod_cast hu0 i g
  have hu1q : ∀ i g, u i g ≤ 1 := by
    intro i g
    exact_mod_cast hu1 i g
  exact solveTwoLP_paperBudget u q Y f M E
    hYnonneg hYcol hYsupport hfInjective hfAllowed
    hq0 hqM hM hu0q hu1q hbudget

end FairDivision.FE.Hardness
