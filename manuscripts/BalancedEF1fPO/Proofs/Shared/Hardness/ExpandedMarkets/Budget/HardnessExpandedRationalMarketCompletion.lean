import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedRationalSourceCompletion
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedPositiveDeficitBound
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedHallMatching
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedSourceRowMass
import Mathlib.Tactic

/-!
# Rational completion from a copied-market answer

The three explicit rational completion formulas inherit the FE paper's
quantitative surplus and positive-price deficit estimates. This is the
rational-output version of the mathematical source-completion theorem;
its finite algorithm and bit-cost account are recorded separately.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open FairDivision.Finite
open RationalColumnFill
open RationalPathMove

/-- Rational source completion with the interpolation/forbidden-mass
bound used by the restricted-HZ recovery argument. -/
theorem exists_expandedSupportedSourceCompletionRat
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
    (c₀ : Fin k) (hk : 0 < k)
    (hgap : (interpolationCount n T : ℝ) +
      expandedForbiddenMass (d := d)
        (fun i g => (u i g : ℝ))
        (fun a g => (x a g : ℝ))
        (fun h => (p h : ℝ)) (ρ : ℝ) < k) :
    let q := expandedSourceCutoffPriceRat (d := d) p ρ c₀
    let Y := expandedRetainedSourceMassRat (d := d) u q x
    ∃ Yfull Z : Fin n → Fin n → ℚ,
      IsColumnStochasticRat Yfull ∧
      SupportedOnRat
        (fun i g => q g = 0 ∨ 0 < u i g) Yfull ∧
      (∀ i g, Y i g ≤ Yfull i g) ∧
      IsColumnStochasticRat Z ∧
      SupportedOnRat
        (fun i g => q g = 0 ∨ 0 < u i g) Z ∧
      (∀ i, rowMassRat Z i = 1) ∧
      (∑ i : Fin n, ∑ g : Fin n,
        |(Z i g : ℝ) - (Yfull i g : ℝ)|) ≤
        2 * n *
          (((interpolationCount n T : ℝ) +
            expandedForbiddenMass (d := d)
              (fun i g => (u i g : ℝ))
              (fun a g => (x a g : ℝ))
              (fun h => (p h : ℝ)) (ρ : ℝ)) / k) := by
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
  let B : ℝ := expandedForbiddenMass (d := d)
    ur xr pr (ρ : ℝ)
  let E : ℝ := ((interpolationCount n T : ℝ) + B) / k
  let R : ℝ := ∑ i : Fin n, rowSurplus Yr i
  let D : ℝ :=
    ∑ g ∈ Finset.univ.filter (fun g : Fin n => qr g ≠ 0),
      columnShortfall Yr g
  have hkreal : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  obtain ⟨f, hfInjective, hfAllowedReal⟩ :=
    expandedSource_allowedMatching_of_forbiddenMassGap
      ur xr pr (ρ : ℝ) hx hp hu hidentical
      c₀ hkreal hgap
  have hfAllowed : ∀ g,
      q g = 0 ∨ 0 < u (f g) g := by
    intro g
    have h := hfAllowedReal g
    change qr g = 0 ∨ 0 < ur (f g) g at h
    rw [← hqcast] at h
    dsimp only [ur] at h
    rcases h with hz | hv
    · exact Or.inl (by exact_mod_cast hz)
    · exact Or.inr (by exact_mod_cast hv)
  have hYnonneg : ∀ i g, 0 ≤ Y i g := by
    intro i g
    have h := expandedRetainedSourceMass_nonneg
      (d := d) ur qr xr hx.1 i g
    change 0 ≤ Yr i g at h
    rw [← hYcast] at h
    dsimp only at h
    exact_mod_cast h
  have hYcol : ∀ g, (∑ i : Fin n, Y i g) ≤ 1 := by
    intro g
    have h := expandedRetainedSourceMass_column_le_one
      (d := d) ur qr xr hx hk g
    change (∑ i : Fin n, Yr i g) ≤ 1 at h
    rw [← hYcast] at h
    dsimp only at h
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
  obtain ⟨Yfull, Z, hYfull, hYfullSupport, hmono,
      hZ, hZsupport, hZrows, hL1⟩ :=
    exists_supportedSourceCompletionRat u q Y
      hYnonneg hYcol hYsupport f
      hfInjective hfAllowed
  have hrow : R ≤ (interpolationCount n T : ℝ) / k :=
    expandedRetainedSourceMass_total_rowSurplus_le
      (d := d) ur qr xr hx hk
  have hshort : (k : ℝ) * D ≤ B :=
    expandedPositiveSource_totalColumnShortfall_le_forbiddenMass
      ur xr pr (ρ : ℝ) hx hp hu hidentical c₀ hk
  have hbudget : R + D ≤ E := by
    calc
      R + D ≤ (interpolationCount n T : ℝ) / k + B / k :=
        add_le_add hrow
          ((le_div_iff₀ hkreal).2
            (by simpa only [mul_comm] using hshort))
      _ = E := (add_div _ _ _).symm
  refine ⟨Yfull, Z, hYfull, hYfullSupport,
    hmono, hZ, hZsupport, hZrows, ?_⟩
  have hR :
      (∑ i : Fin n,
        rowSurplus (fun a g => (Y a g : ℝ)) i) = R := by
    simpa [R] using congrArg
      (fun W : Fin n → Fin n → ℝ =>
        ∑ i : Fin n, rowSurplus W i) hYcast
  have hD :
      (∑ g ∈ Finset.univ.filter
          (fun g : Fin n => q g ≠ 0),
        columnShortfall (fun a h => (Y a h : ℝ)) g) = D := by
    have hq : Finset.univ.filter (fun g : Fin n => q g ≠ 0) =
        Finset.univ.filter (fun g : Fin n => qr g ≠ 0) := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hqcast]
      change q g ≠ 0 ↔ (q g : ℝ) ≠ 0
      exact (Rat.cast_ne_zero (α := ℝ) (p := q g)).symm
    rw [hq]
    simpa [D] using congrArg
      (fun W : Fin n → Fin n → ℝ =>
        ∑ g ∈ Finset.univ.filter
          (fun g : Fin n => qr g ≠ 0),
            columnShortfall W g) hYcast
  rw [hR, hD] at hL1
  exact hL1.trans
    (mul_le_mul_of_nonneg_left hbudget (by positivity))

end FairDivision.FE.Hardness
