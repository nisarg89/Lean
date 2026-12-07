import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedRestrictedHZRecovery
import Mathlib.Tactic

/-!
# Restricted HZ recovery from a specified source matrix

The manuscript's final spending and best-response argument depends on
quantitative properties of a completed source matrix.  This theorem
states those properties as inputs, permitting the exact two-LP decoder
to supply the matrix while retaining the paper's downstream argument.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open FairDivision.Finite

/-- The final FE source argument applied to specified completion and
correction matrices, with no existential matrix selection inside the
statement. -/
theorem restrictedApproxHZ_of_expandedRecoveryWitness
    {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (α ξ p s : Fin (expandedAgentCount n k T) → ℝ)
    (ρ σ θ e M ζ : ℝ) (c₀ : Fin k)
    (Yfull Z : Fin n → Fin n → ℝ)
    (hx : IsMatchingFractional x)
    (hsupport : IsMatchingPriceSupport
      (expandedSquareValueExplicit (d := d) u) x α ξ p s)
    (hp0 : ∀ h, 0 ≤ p h)
    (hu0 : ∀ i g, 0 ≤ u i g)
    (hu1 : ∀ i g, u i g ≤ 1)
    (hidentical : ∀ g h,
      (∀ a, expandedSquareValueExplicit (d := d) u a g =
        expandedSquareValueExplicit (d := d) u a h) →
      p g = p h)
    (hzeroExpanded : ∀ h,
      (∀ a, expandedSquareValueExplicit (d := d) u a h = 0) →
      p h = 0)
    (hzeroSource : ∃ g : Fin n, ∀ i, u i g = 0)
    (hk : 0 < k)
    (hρ : 0 < ρ) (hρsmall : ρ ≤ 1 / 100)
    (hσ : 0 ≤ σ) (hσsmall : σ ≤ ρ / 10000)
    (hM : 0 ≤ M)
    (hqM : ∀ g,
      expandedSourceCutoffPrice (d := d) p ρ c₀ g ≤ M)
    (hweight : ∀ i : Fin n, ∀ a : Fin k,
      1 - 2 * ρ ≤
        α (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))))
    (hspendLower : ∀ i : Fin n, ∀ a : Fin k,
      1 - ρ ≤ matchingSpending p x
        (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))))
    (hspendUpper : ∀ b, matchingSpending p x b ≤ 1)
    (hslack : ∀ i : Fin n, ∀ a : Fin k,
      s (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))) ≤ σ)
    (hUniversal : ∀ i : Fin n, ∀ a : Fin k,
      bundleMass x (expandedUniversalSet n k T d)
        (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))) ≤ θ + e)
    (hbudgetError : M * (2 * n + 1) *
      (((interpolationCount n T : ℝ) +
        expandedForbiddenMass (d := d) u x p ρ) / k) ≤ ζ)
    (hutilityError : 5 * ρ + θ + e +
      2 * n * (((interpolationCount n T : ℝ) +
        expandedForbiddenMass (d := d) u x p ρ) / k) ≤ ζ)
    (hZcol : IsColumnStochastic Z)
    (hZrows : ∀ i, rowMass Z i = 1)
    (hZsupport : SupportedOn
      (fun i g =>
        expandedSourceCutoffPrice (d := d) p ρ c₀ g = 0 ∨
        0 < u i g) Z)
    (hmono : ∀ i g,
      expandedRetainedSourceMass (d := d) u
        (expandedSourceCutoffPrice (d := d) p ρ c₀)
        x i g ≤ Yfull i g)
    (hL1 :
      (∑ i : Fin n, ∑ g : Fin n,
        |Z i g - Yfull i g|) ≤
      2 * n *
        (((interpolationCount n T : ℝ) +
          expandedForbiddenMass (d := d) u x p ρ) / k))
    (hpriceRaw : ∀ i,
      (∑ g : Fin n,
        expandedSourceCutoffPrice (d := d) p ρ c₀ g *
          Z i g) ≤
      (∑ g : Fin n,
        expandedSourceCutoffPrice (d := d) p ρ c₀ g *
          expandedRetainedSourceMass (d := d) u
            (expandedSourceCutoffPrice (d := d) p ρ c₀)
            x i g) +
        M *
          (∑ g ∈ Finset.univ.filter (fun g : Fin n =>
            expandedSourceCutoffPrice (d := d) p ρ c₀ g ≠ 0),
            columnShortfall
              (expandedRetainedSourceMass (d := d) u
                (expandedSourceCutoffPrice (d := d) p ρ c₀)
                x) g) +
        M * (2 * n *
          (((interpolationCount n T : ℝ) +
            expandedForbiddenMass (d := d) u x p ρ) / k))) :
    IsRestrictedApproxHZ ζ u Z
      (expandedSourceCutoffPrice (d := d) p ρ c₀) := by
  classical
  let q : Fin n → ℝ :=
    expandedSourceCutoffPrice (d := d) p ρ c₀
  let Y : Fin n → Fin n → ℝ :=
    expandedRetainedSourceMass (d := d) u q x
  let B : ℝ := expandedForbiddenMass (d := d) u x p ρ
  let E : ℝ := ((interpolationCount n T : ℝ) + B) / k
  have hq0 : ∀ g, 0 ≤ q g :=
    fun g => expandedSourceCutoffPrice_nonneg p ρ hp0 c₀ g
  obtain ⟨gzero, hgzero⟩ := hzeroSource
  have hqzero : q gzero = 0 :=
    expandedSourceCutoffPrice_zero_of_globalZero u p ρ
      (le_of_lt hρ) hzeroExpanded c₀ gzero hgzero
  have hshort : (k : ℝ) *
      (∑ g ∈ Finset.univ.filter (fun g : Fin n => q g ≠ 0),
        columnShortfall Y g) ≤ B :=
    expandedPositiveSource_totalColumnShortfall_le_forbiddenMass
      u x p ρ hx hp0 hu0 hidentical c₀ hk
  have hretained (i : Fin n) :
      (∑ g : Fin n, q g * Y i g) ≤
        ((k : ℝ) + ((2 * T - 1 : ℕ) : ℝ) * M) / k :=
    expandedRetainedSourceMass_price_le u x p ρ M c₀
      hx hp0 hidentical hqM hM i
      (fun a => hspendUpper _) hk
  have hspending (i : Fin n) :
      matchingSpending q Z i ≤ 1 + ζ := by
    have hcost := expandedSource_spending_constant i M B
      (∑ g ∈ Finset.univ.filter (fun g : Fin n => q g ≠ 0),
        columnShortfall Y g)
      (∑ g : Fin n, q g * Y i g)
      (∑ g : Fin n, q g * Z i g)
      hk hM hshort (hretained i) (hpriceRaw i)
    have hswap : matchingSpending q Z i =
        ∑ g : Fin n, q g * Z i g := by
      unfold matchingSpending
      apply Finset.sum_congr rfl
      intro g _
      ring
    rw [hswap]
    linarith [hbudgetError]
  have hbest : IsHZApproxBestResponse ζ u Z q :=
    expandedRecoveredSource_bestResponse u x α ξ p s
      ρ σ θ e (2 * n * E) ζ c₀ Yfull Z hsupport
      hu0 hu1 hx.1 hk hρ hρsmall hσ hσsmall
      hweight hspendLower hslack hUniversal
      hmono hL1 hutilityError
  refine ⟨?_, hq0, ⟨gzero, hqzero⟩,
    hspending, hbest, ?_⟩
  · exact matchingFractional_of_columnStochastic_rowOne
      Z hZcol hZrows
  · exact noZeroValueExpenditure_of_supportedAllowed
      u Z q hZsupport

end FairDivision.FE.Hardness
