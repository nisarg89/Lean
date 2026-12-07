import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalMarketTwoLP
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessRationalSourceSupportCore
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryWitnessHZ
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLPBudget
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalNormalizedPrices
import Mathlib.Tactic

/-!
# Restricted HZ conclusion for the actual rational two-LP answer

The two parsed exact-LP replies contain rational source matrices.
Their casts satisfy the specified recovery-witness theorem, so the
manuscript's final expenditure and best-response argument applies to
the exact matrices returned by the answer map.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open FairDivision.Finite
open RationalPathMove
open RationalColumnFill
open SourceColumnLP
open SourceTwoLP
open SupportCorrectionLP

/-- The actual rational two-LP source answer satisfies restricted
approximate HZ whenever the expanded dual has the manuscript's
already isolated numerical consequences. -/
theorem restrictedHZ_of_expandedRationalTwoLP
    {n k T d : ℕ}
    (u : Fin n → Fin n → ℚ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℚ)
    (α ξ p s : Fin (expandedAgentCount n k T) → ℚ)
    (ρ M : ℚ) (σ θ e ζ : ℝ) (c₀ : Fin k)
    (hx : IsMatchingFractional
      (fun a g => (x a g : ℝ)))
    (hsupport : IsMatchingPriceSupport
      (expandedSquareValueExplicit (d := d)
        (fun i g => (u i g : ℝ)))
      (fun a g => (x a g : ℝ))
      (fun a => (α a : ℝ))
      (fun a => (ξ a : ℝ))
      (fun g => (p g : ℝ))
      (fun a => (s a : ℝ)))
    (hp0 : ∀ h, 0 ≤ (p h : ℝ))
    (hu0 : ∀ i g, 0 ≤ (u i g : ℝ))
    (hu1 : ∀ i g, (u i g : ℝ) ≤ 1)
    (hidentical : ∀ g h,
      (∀ a, expandedSquareValueExplicit (d := d)
        (fun i j => (u i j : ℝ)) a g =
        expandedSquareValueExplicit (d := d)
          (fun i j => (u i j : ℝ)) a h) →
      (p g : ℝ) = (p h : ℝ))
    (hzeroExpanded : ∀ h,
      (∀ a, expandedSquareValueExplicit (d := d)
        (fun i j => (u i j : ℝ)) a h = 0) →
      (p h : ℝ) = 0)
    (hzeroSource : ∃ g : Fin n,
      ∀ i, u i g = 0)
    (hk : 0 < k)
    (hgap : (interpolationCount n T : ℝ) +
      expandedForbiddenMass (d := d)
        (fun i g => (u i g : ℝ))
        (fun a g => (x a g : ℝ))
        (fun h => (p h : ℝ)) (ρ : ℝ) < k)
    (hρ : 0 < (ρ : ℝ))
    (hρsmall : (ρ : ℝ) ≤ 1 / 100)
    (hσ : 0 ≤ σ) (hσsmall : σ ≤ (ρ : ℝ) / 10000)
    (hM : 0 ≤ M)
    (hqM : ∀ g,
      expandedSourceCutoffPriceRat (d := d) p ρ c₀ g ≤ M)
    (hweight : ∀ i : Fin n, ∀ a : Fin k,
      1 - 2 * (ρ : ℝ) ≤
        (α (expandedAgentCode n k T
          (Sum.inl (Sum.inl (i, a)))) : ℝ))
    (hspendLower : ∀ i : Fin n, ∀ a : Fin k,
      1 - (ρ : ℝ) ≤ matchingSpending
        (fun g => (p g : ℝ))
        (fun a g => (x a g : ℝ))
        (expandedAgentCode n k T
          (Sum.inl (Sum.inl (i, a)))))
    (hspendUpper : ∀ b,
      matchingSpending
        (fun g => (p g : ℝ))
        (fun a g => (x a g : ℝ)) b ≤ 1)
    (hslack : ∀ i : Fin n, ∀ a : Fin k,
      (s (expandedAgentCode n k T
        (Sum.inl (Sum.inl (i, a)))) : ℝ) ≤ σ)
    (hUniversal : ∀ i : Fin n, ∀ a : Fin k,
      bundleMass
        (fun a g => (x a g : ℝ))
        (expandedUniversalSet n k T d)
        (expandedAgentCode n k T
          (Sum.inl (Sum.inl (i, a)))) ≤ θ + e)
    (hbudgetError : (M : ℝ) * (2 * n + 1) *
      (((interpolationCount n T : ℝ) +
        expandedForbiddenMass (d := d)
          (fun i g => (u i g : ℝ))
          (fun a g => (x a g : ℝ))
          (fun h => (p h : ℝ)) (ρ : ℝ)) / k) ≤ ζ)
    (hutilityError : 5 * (ρ : ℝ) + θ + e +
      2 * n *
        (((interpolationCount n T : ℝ) +
          expandedForbiddenMass (d := d)
            (fun i g => (u i g : ℝ))
            (fun a g => (x a g : ℝ))
            (fun h => (p h : ℝ)) (ρ : ℝ)) / k) ≤ ζ) :
    let q := expandedSourceCutoffPriceRat (d := d) p ρ c₀
    let Y := expandedRetainedSourceMassRat (d := d) u q x
    ∃ F Z : Fin n → Fin n → ℚ,
      solveColumn? (sourceAllowedBool u q) Y q M = some F ∧
      solveCorrection? (sourceAllowedBool u q) F
        (correctionBudget F) = some Z ∧
      IsRestrictedApproxHZ ζ
        (fun i g => (u i g : ℝ))
        (fun i g => (Z i g : ℝ))
        (fun g => (q g : ℝ)) := by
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
  let E : ℝ :=
    ((interpolationCount n T : ℝ) +
      expandedForbiddenMass (d := d) ur xr pr (ρ : ℝ)) /
      (k : ℝ)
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
  have hq0 : ∀ g, 0 ≤ q g := by
    intro g
    have hpn : ∀ h, 0 ≤ p h := by
      intro h
      exact_mod_cast hp0 h
    exact priceAfterCutoffRat_nonneg p ρ hpn _
  have hu0q : ∀ i g, 0 ≤ u i g := by
    intro i g
    exact_mod_cast hu0 i g
  have hu1q : ∀ i g, u i g ≤ 1 := by
    intro i g
    exact_mod_cast hu1 i g
  have hMq : 0 ≤ M := hM
  obtain ⟨F, Z, hcolumnWord, hcorrectionWord,
    hF, hZ, hZsupport, hZrows, hmono,
    hcost, hprice, _hutility⟩ :=
    exists_expandedSupportedSourceTwoLP
      u x p ρ M hx hp0 hu0 hu1 hidentical
      c₀ hk hq0 hqM hMq hgap
  let Fr : Fin n → Fin n → ℝ :=
    fun i g => (F i g : ℝ)
  let Zr : Fin n → Fin n → ℝ :=
    fun i g => (Z i g : ℝ)
  have hZcolReal : IsColumnStochastic Zr :=
    isColumnStochasticRat_cast Z hZ
  have hZrowReal : ∀ i, rowMass Zr i = 1 := by
    intro i
    have hi := congrArg (fun t : ℚ => (t : ℝ))
      (hZrows i)
    simpa [rowMassRat_cast, Zr] using hi
  have hZsupportReal : SupportedOn
      (fun i g => qr g = 0 ∨ 0 < ur i g) Zr := by
    rw [← hqcast]
    exact rationalSourceSupport_cast u q Z hZsupport
  have hmonoReal : ∀ i g, Yr i g ≤ Fr i g := by
    intro i g
    have hi : (Y i g : ℝ) ≤ (F i g : ℝ) :=
      by exact_mod_cast hmono i g
    simpa only [← hYcast] using hi
  have hD : (selectedDeficit Y q : ℝ) =
      ∑ g ∈ Finset.univ.filter
        (fun g : Fin n => qr g ≠ 0),
        columnShortfall Yr g := by
    have hfilter :
        Finset.univ.filter (fun g : Fin n => q g ≠ 0) =
          Finset.univ.filter (fun g : Fin n => qr g ≠ 0) := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ,
        true_and]
      rw [← hqcast]
      change q g ≠ 0 ↔ (q g : ℝ) ≠ 0
      exact_mod_cast (show q g ≠ 0 ↔ q g ≠ 0 by rfl)
    rw [selectedDeficit_cast, hfilter]
    simpa [Yr] using congrArg
      (fun W : Fin n → Fin n → ℝ =>
        ∑ g ∈ Finset.univ.filter
          (fun g : Fin n => qr g ≠ 0),
          columnShortfall W g) hYcast
  have hpriceReal (i : Fin n) :
      (∑ g : Fin n, qr g * Zr i g) ≤
      (∑ g : Fin n, qr g * Yr i g) +
        (M : ℝ) *
          (∑ g ∈ Finset.univ.filter
            (fun g : Fin n => qr g ≠ 0),
            columnShortfall Yr g) +
        (M : ℝ) * (2 * n * E) := by
    rw [← hD, ← hqcast, ← hYcast]
    simpa only [Zr, mul_assoc] using hprice i
  have hcostReal :
      (∑ i : Fin n, ∑ g : Fin n,
        |Zr i g - Fr i g|) ≤ 2 * n * E := by
    simpa [Fr, Zr, E] using hcost
  have hzeroReal : ∃ g : Fin n, ∀ i, ur i g = 0 := by
    obtain ⟨g, hg⟩ := hzeroSource
    refine ⟨g,fun i => ?_⟩
    change (u i g : ℝ) = 0
    exact_mod_cast hg i
  have hqMReal : ∀ g, qr g ≤ (M : ℝ) := by
    intro g
    rw [← hqcast]
    change (q g : ℝ) ≤ (M : ℝ)
    exact_mod_cast hqM g
  have hHZ := restrictedApproxHZ_of_expandedRecoveryWitness
    ur xr (fun i => (α i : ℝ))
    (fun i => (ξ i : ℝ)) pr
    (fun i => (s i : ℝ))
    (ρ : ℝ) σ θ e (M : ℝ) ζ c₀ Fr Zr
    hx hsupport hp0 hu0 hu1 hidentical
    hzeroExpanded hzeroReal hk hρ hρsmall
    hσ hσsmall (by exact_mod_cast hM)
    hqMReal hweight hspendLower hspendUpper
    hslack hUniversal hbudgetError hutilityError
    hZcolReal hZrowReal hZsupportReal hmonoReal
    hcostReal hpriceReal
  refine ⟨F, Z, hcolumnWord, hcorrectionWord, ?_⟩
  change IsRestrictedApproxHZ ζ ur Zr (fun g => (q g : ℝ))
  rw [hqcast]
  exact hHZ

end FairDivision.FE.Hardness
