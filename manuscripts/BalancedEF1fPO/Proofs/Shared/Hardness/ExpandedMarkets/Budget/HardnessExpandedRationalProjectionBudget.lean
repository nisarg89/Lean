import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalMarketCompletion
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLPBudget
import Mathlib.Tactic

/-!
# Rational source projection and the paper's correction budget

The copied-market answer determines rational cutoff prices and retained
source mass.  Their real casts are exactly the manuscript's projection.
The row-surplus plus positive-price deficit is bounded by the displayed
interpolation and forbidden-mass terms.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open FairDivision.Finite
open RationalColumnFill
open RationalPathMove
open SourceColumnLP

/-- The retained rational projection is nonnegative, column
sub-stochastic, supported, and within the manuscript's correction
budget. -/
theorem expandedRetainedSourceMassRat_budget
    {n k T d : ℕ}
    (u : Fin n → Fin n → ℚ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℚ)
    (p : Fin (expandedAgentCount n k T) → ℚ)
    (ρ : ℚ)
    (hx : IsMatchingFractional
      (fun a g => (x a g : ℝ)))
    (hp : ∀ h, 0 ≤ (p h : ℝ))
    (hu : ∀ i g, 0 ≤ (u i g : ℝ))
    (hidentical : ∀ g h,
      (∀ a, expandedSquareValueExplicit (d := d)
        (fun i j => (u i j : ℝ)) a g =
        expandedSquareValueExplicit (d := d)
          (fun i j => (u i j : ℝ)) a h) →
      (p g : ℝ) = (p h : ℝ))
    (c₀ : Fin k) (hk : 0 < k) :
    let q := expandedSourceCutoffPriceRat (d := d) p ρ c₀
    let Y := expandedRetainedSourceMassRat (d := d) u q x
    (∀ i g, 0 ≤ Y i g) ∧
      (∀ g, (∑ i : Fin n, Y i g) ≤ 1) ∧
      SupportedOnRat
        (fun i g => q g = 0 ∨ 0 < u i g) Y ∧
      (surplusBudget Y q : ℝ) ≤
        (((interpolationCount n T : ℝ) +
          expandedForbiddenMass (d := d)
            (fun i g => (u i g : ℝ))
            (fun a g => (x a g : ℝ))
            (fun h => (p h : ℝ)) (ρ : ℝ)) /
          (k : ℝ)) := by
  classical
  let ur : Fin n → Fin n → ℝ := fun i g => (u i g : ℝ)
  let xr : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ :=
    fun a g => (x a g : ℝ)
  let pr : Fin (expandedAgentCount n k T) → ℝ :=
    fun h => (p h : ℝ)
  let q : Fin n → ℚ :=
    expandedSourceCutoffPriceRat (d := d) p ρ c₀
  let qr : Fin n → ℝ :=
    expandedSourceCutoffPrice (d := d) pr (ρ : ℝ) c₀
  let Y : Fin n → Fin n → ℚ :=
    expandedRetainedSourceMassRat (d := d) u q x
  let Yr : Fin n → Fin n → ℝ :=
    expandedRetainedSourceMass (d := d) ur qr xr
  have hqcast : (fun g => (q g : ℝ)) = qr := by
    funext g
    exact expandedSourceCutoffPriceRat_cast
      (d := d) p ρ c₀ g
  have hYcast : (fun i g => (Y i g : ℝ)) = Yr := by
    funext i g
    simpa [Y, Yr, ur, xr, q, qr,
      expandedSourceCutoffPriceRat_cast] using
      (expandedRetainedSourceMassRat_cast
        (d := d) u q x i g)
  have hYnonneg : ∀ i g, 0 ≤ Y i g := by
    intro i g
    have h := expandedRetainedSourceMass_nonneg
      (d := d) ur qr xr hx.1 i g
    change 0 ≤ Yr i g at h
    rw [← hYcast] at h
    change 0 ≤ (Y i g : ℝ) at h
    exact_mod_cast h
  have hYcol : ∀ g, (∑ i : Fin n, Y i g) ≤ 1 := by
    intro g
    have h := expandedRetainedSourceMass_column_le_one
      (d := d) ur qr xr hx hk g
    change (∑ i : Fin n, Yr i g) ≤ 1 at h
    rw [← hYcast] at h
    change (∑ i : Fin n, (Y i g : ℝ)) ≤ 1 at h
    exact_mod_cast h
  have hYsupport : SupportedOnRat
      (fun i g => q g = 0 ∨ 0 < u i g) Y := by
    intro i g hy
    by_contra hnot
    have hq : q g ≠ 0 := fun hz => hnot (Or.inl hz)
    have hu0 : ¬ 0 < u i g := fun hv => hnot (Or.inr hv)
    have hz : Y i g = 0 := by
      simp [Y, expandedRetainedSourceMassRat, hq, hu0]
    exact hy hz
  let B : ℝ := expandedForbiddenMass (d := d)
    ur xr pr (ρ : ℝ)
  let R : ℝ := ∑ i : Fin n, rowSurplus Yr i
  let D : ℝ :=
    ∑ g ∈ Finset.univ.filter (fun g : Fin n => qr g ≠ 0),
      columnShortfall Yr g
  have hrow : R ≤ (interpolationCount n T : ℝ) / k :=
    expandedRetainedSourceMass_total_rowSurplus_le
      (d := d) ur qr xr hx hk
  have hshort : (k : ℝ) * D ≤ B :=
    expandedPositiveSource_totalColumnShortfall_le_forbiddenMass
      ur xr pr (ρ : ℝ) hx hp hu hidentical c₀ hk
  have hkreal : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hbudget : R + D ≤
      ((interpolationCount n T : ℝ) + B) / k := by
    calc
      R + D ≤ (interpolationCount n T : ℝ) / k +
          B / k :=
        add_le_add hrow
          ((le_div_iff₀ hkreal).2
            (by simpa only [mul_comm] using hshort))
      _ = ((interpolationCount n T : ℝ) + B) / k :=
        (add_div _ _ _).symm
  have hR :
      (∑ i : Fin n,
        rowSurplus (fun a g => (Y a g : ℝ)) i) = R := by
    simpa [R] using congrArg
      (fun W : Fin n → Fin n → ℝ =>
        ∑ i : Fin n, rowSurplus W i) hYcast
  have hD :
      (∑ g ∈ Finset.univ.filter
          (fun g : Fin n => q g ≠ 0),
        columnShortfall
          (fun a h => (Y a h : ℝ)) g) = D := by
    have hq : Finset.univ.filter (fun g : Fin n => q g ≠ 0) =
        Finset.univ.filter (fun g : Fin n => qr g ≠ 0) := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hqcast]
      change q g ≠ 0 ↔ (q g : ℝ) ≠ 0
      exact_mod_cast (Iff.rfl : q g ≠ 0 ↔ q g ≠ 0)
    rw [hq]
    simpa [D] using congrArg
      (fun W : Fin n → Fin n → ℝ =>
        ∑ g ∈ Finset.univ.filter
          (fun g : Fin n => qr g ≠ 0),
            columnShortfall W g) hYcast
  have hbudgetRat : (surplusBudget Y q : ℝ) ≤
      ((interpolationCount n T : ℝ) + B) / k := by
    rw [surplusBudget_cast, hR, hD]
    exact hbudget
  exact ⟨hYnonneg, hYcol, hYsupport,
    hbudgetRat⟩

end FairDivision.FE.Hardness
