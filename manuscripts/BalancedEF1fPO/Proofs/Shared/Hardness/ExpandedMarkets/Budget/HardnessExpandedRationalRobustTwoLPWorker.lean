import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalRawDual
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalNormalizedPrices
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalNormalizedRecoveryBridge
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedNormalizedMarket
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessShiftFairness
import Mathlib.Tactic

/-!
# Exact rational two-LP recovery from a robust copied-market answer

The common-gain exact LP gives rational supporting prices and a
positive rational expenditure scale.  We normalize all dual variables
by this scale, carry the manuscript's spending, weight, and slack
bounds, and apply the rational two-LP source answer map.  This module
is the answer-level version of the mathematical copied-market
recovery theorem.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open FairDivision.Finite
open RationalPathMove
open RationalColumnFill
open SourceColumnLP
open SourceTwoLP
open SupportCorrectionLP
open RationalCommonLP

/-- Apply the manuscript normalization and recovery argument to a specified raw dual. -/
theorem restrictedHZ_of_expandedRationalGivenRawDual
    {n k T d : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hd : 0 < d)
    (hdiv : d ∣ k) (hT : 0 < T) (hTtwo : 2 * T ≤ k)
    (u : Fin n → Fin n → ℚ)
    (hsource : ∀ i g,
      (u i g : ℝ) = 0 ∨
      (u i g : ℝ) = 1 / 2 ∨
      (u i g : ℝ) = 1)
    (hclasses : SourceClassCovered
      (fun i g => (u i g : ℝ)))
    (hzeroSource : ∃ g : Fin n, ∀ i, u i g = 0)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℚ)
    (hx : IsMatchingFractional
      (fun a g => (x a g : ℝ)))
    (e c : ℝ) (ρ : ℚ) (ζ : ℝ)
    (hEF : AdditiveEF e
      (expandedSquareValueExplicit (d := d)
        (fun i g => (u i g : ℝ)))
      (fun a g => (x a g : ℝ)))
    (he0 : 0 ≤ e) (hesmall : e ≤ 1 / 1200)
    (hc0 : 0 ≤ c)
    (hcsmall : c ≤ (1 / 24 : ℝ) / 2)
    (hθsmall : 1 / (d : ℝ) ≤ 1 / 1200)
    (hrobust :
      commonGainSup
        (expandedSquareValueExplicit (d := d)
          (fun i g => (u i g : ℝ)))
        (fun a g => (x a g : ℝ)) ≤
          c / (expandedAgentCount n k T : ℝ))
    (hρ : 0 < ρ)
    (hρsmall : (ρ : ℝ) ≤ 1 / 100)
    (hσsmall : (144 * (d : ℝ) * c) ≤
      (ρ : ℝ) / 10000)
    (hζ : 0 < ζ)
    (hρζ : (ρ : ℝ) ≤ ζ / 100)
    (hθζ : 1 / (d : ℝ) ≤ ζ / 100)
    (heζ : e ≤ ζ / 100)
    (hbudget :
      2 * (144 * (d : ℝ)) *
        (2 / (T : ℝ) + 6 * (T : ℝ) * e + 2 * e) +
        8 * (144 * (d : ℝ) * c) ≤ (ρ : ℝ))
    (hcopyGap : interpolationCount n T + 1 < k)
    (hcopyBudget :
      100 * (144 * (d : ℝ)) *
        (2 * (n : ℝ) + 1) *
        ((interpolationCount n T : ℝ) + 1) ≤
          ζ * (k : ℝ))
    (α ξ p s : Fin (expandedAgentCount n k T) → ℚ) (bmax : ℚ)
    (jmax imax : Fin (expandedAgentCount n k T))
    (hα0 : ∀ i, 0 ≤ α i) (hαsum : (∑ i, α i) = 1)
    (hξ0 : ∀ i, 0 ≤ ξ i) (hp0 : ∀ g, 0 ≤ p g)
    (hsupport : IsMatchingPriceSupport
      (expandedSquareValueExplicit (d := d) (fun i g => (u i g : ℝ)))
      (fun a g => (x a g : ℝ))
      (fun i => (α i : ℝ)) (fun i => (ξ i : ℝ))
      (fun g => (p g : ℝ)) (fun i => (s i : ℝ)))
    (hs0 : ∀ i, 0 ≤ s i)
    (hsum : ((∑ i, s i : ℚ) : ℝ) ≤ c / (expandedAgentCount n k T : ℝ))
    (hidentical : ∀ g h,
      (∀ a, expandedSquareValueExplicit (d := d) (fun i j => (u i j : ℝ)) a g =
        expandedSquareValueExplicit (d := d) (fun i j => (u i j : ℝ)) a h) → p g = p h)
    (hzeroExpanded : ∀ g,
      (∀ a, expandedSquareValueExplicit (d := d) (fun i j => (u i j : ℝ)) a g = 0) → p g = 0)
    (hprice : ∀ m : ℚ, (∀ i, α i ≤ m) → ∀ g, p g ≤ m)
    (hbmax : 0 < bmax) (hupper : ∀ i, spendingRat p x i ≤ bmax)
    (hattain : spendingRat p x jmax = bmax)
    (hαmax : ∀ i, α i ≤ α imax)
    (hrecip : 1 / (expandedAgentCount n k T : ℝ) ≤ (α imax : ℝ))
    (hbound : (1 / 24 : ℝ) * (1 / (d : ℝ)) * (α imax : ℝ) ≤ 6 * (bmax : ℝ)) :
    let pnorm := normalizedPriceRat p bmax
    ∃ F Z : Fin n → Fin n → ℚ,
      let q := expandedSourceCutoffPriceRat (d := d)
        pnorm ρ ⟨0, hk⟩
      let Y := expandedRetainedSourceMassRat (d := d)
        u q x
      solveColumn? (sourceAllowedBool u q) Y q
        (144 * d : ℚ) = some F ∧
      solveCorrection? (sourceAllowedBool u q) F
        (correctionBudget F) = some Z ∧
      IsRestrictedApproxHZ ζ
        (fun i g => (u i g : ℝ))
        (fun i g => (Z i g : ℝ))
        (fun g => (q g : ℝ)) := by
  let ur : Fin n → Fin n → ℝ :=
    fun i g => (u i g : ℝ)
  let xr : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ :=
    fun a g => (x a g : ℝ)
  let M : ℚ := 144 * d
  let σ : ℝ := (M : ℝ) * c
  let α' : Fin (expandedAgentCount n k T) → ℚ :=
    fun i => α i / bmax
  let ξ' : Fin (expandedAgentCount n k T) → ℚ :=
    fun i => ξ i / bmax
  let p' : Fin (expandedAgentCount n k T) → ℚ :=
    fun g => p g / bmax
  let s' : Fin (expandedAgentCount n k T) → ℚ :=
    fun i => s i / bmax
  have hbmaxReal : (0 : ℝ) < (bmax : ℝ) := by
    exact_mod_cast hbmax
  have hdreal : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hdenom : (0 : ℝ) < 24 * d := by positivity
  have hbound' : (α imax : ℝ) ≤
      (M : ℝ) * (bmax : ℝ) := by
    have hrewrite :
        (1 / 24 : ℝ) * (1 / (d : ℝ)) *
          (α imax : ℝ) =
          (α imax : ℝ) / (24 * (d : ℝ)) := by
      ring
    rw [hrewrite] at hbound
    have hmul := (div_le_iff₀ hdenom).1 hbound
    dsimp [M]
    push_cast
    nlinarith [hmul]
  have hweights : ∀ i,
      α i ≤ M * bmax := by
    intro i
    have hmax : (α i : ℝ) ≤ (α imax : ℝ) := by exact_mod_cast hαmax i
    have hreal : (α i : ℝ) ≤
        (M : ℝ) * (bmax : ℝ) :=
      hmax.trans hbound'
    exact_mod_cast hreal
  have hA : 0 < expandedAgentCount n k T := by
    unfold expandedAgentCount
    have hcopy : 0 < 2 * k * n :=
      Nat.mul_pos (Nat.mul_pos
        (by decide : 0 < 2) hk) hn
    omega
  have hAreal : (0 : ℝ) <
      expandedAgentCount n k T :=
    Nat.cast_pos.mpr hA
  have hslackSum :
      (∑ i : Fin (expandedAgentCount n k T),
        (s i : ℝ)) ≤ σ * (bmax : ℝ) := by
    have hrecipBound :
        1 / (expandedAgentCount n k T : ℝ) ≤
          (M : ℝ) * (bmax : ℝ) :=
      hrecip.trans hbound'
    calc
      _ ≤ c / (expandedAgentCount n k T : ℝ) := by exact_mod_cast hsum
      _ = c * (1 / (expandedAgentCount n k T : ℝ)) := by
        ring
      _ ≤ c * ((M : ℝ) * (bmax : ℝ)) :=
        mul_le_mul_of_nonneg_left hrecipBound hc0
      _ = σ * (bmax : ℝ) := by
        ring
  have hratio :
      (universalGoodCount n k d : ℝ) ≤
        (n * k : ℝ) * (1 / (d : ℝ)) := by
    rw [universalGoodCount_ratio n k d hd hdiv]
    have heq : (n * k : ℝ) / d =
        (n * k : ℝ) * (1 / (d : ℝ)) := by
      ring
    exact le_of_eq heq
  have hU : ∀ i,
      crossValue
        (expandedSquareValueExplicit (d := d) ur)
        xr i i ≤ 1 := by
    intro i
    have hw : ∀ a g,
        0 ≤ expandedSquareValueExplicit (d := d)
          ur a g ∧
        expandedSquareValueExplicit (d := d)
          ur a g ≤ 1 :=
      fun a g => expandedValue_unitBounds (k := k) (T := T) (d := d) ur hsource
        ((expandedAgentCode n k T).symm a) ((expandedGoodCode n k T d).symm g)
    exact (crossValue_unit_interval
      (expandedSquareValueExplicit (d := d) ur)
      xr hw hx i i).2
  have hM : (1 : ℚ) ≤ M := by
    dsimp [M]
    have hdOne : 1 ≤ d := by omega
    exact_mod_cast (by omega : (1 : ℕ) ≤ 144 * d)
  have hσ0 : 0 ≤ σ := by
    dsimp [σ, M]
    positivity
  let αr : Fin (expandedAgentCount n k T) → ℝ :=
    fun i => (α i : ℝ)
  let ξr : Fin (expandedAgentCount n k T) → ℝ :=
    fun i => (ξ i : ℝ)
  let pr : Fin (expandedAgentCount n k T) → ℝ :=
    fun g => (p g : ℝ)
  let sr : Fin (expandedAgentCount n k T) → ℝ :=
    fun i => (s i : ℝ)
  have hαreal : ∀ i, 0 ≤ αr i := by
    intro i
    change (0 : ℝ) ≤ (α i : ℝ)
    exact_mod_cast hα0 i
  have hξreal : ∀ i, 0 ≤ ξr i := by
    intro i
    change (0 : ℝ) ≤ (ξ i : ℝ)
    exact_mod_cast hξ0 i
  have hsreal : ∀ i, 0 ≤ sr i := by
    intro i
    change (0 : ℝ) ≤ (s i : ℝ)
    exact_mod_cast hs0 i
  have hupperReal : ∀ i,
      matchingSpending pr xr i ≤ (bmax : ℝ) := by
    intro i
    have hi := hupper i
    have hiReal : (spendingRat p x i : ℝ) ≤
        (bmax : ℝ) := by exact_mod_cast hi
    simpa [pr, xr, expandedSpendingRat_cast] using hiReal
  have hattainReal :
      matchingSpending pr xr jmax = (bmax : ℝ) := by
    have hi := congrArg (fun z : ℚ => (z : ℝ)) hattain
    simpa [pr, xr, expandedSpendingRat_cast] using hi
  have hweightsReal : ∀ i,
      αr i ≤ (M : ℝ) * (bmax : ℝ) := by
    intro i
    change (α i : ℝ) ≤ (M : ℝ) * (bmax : ℝ)
    exact_mod_cast hweights i
  have hαmax0 : 0 ≤
      (M : ℝ) * (bmax : ℝ) := by
    positivity
  have hsupport' : IsMatchingPriceSupport
      (expandedSquareValueExplicit (d := d) ur)
      xr
      (fun i => (α' i : ℝ))
      (fun i => (ξ' i : ℝ))
      (fun g => (p' g : ℝ))
      (fun i => (s' i : ℝ)) := by
    simpa [α', ξ', p', s', Rat.cast_div] using
      matchingPriceSupport_div
        (expandedSquareValueExplicit (d := d) ur)
        xr αr ξr pr sr (bmax : ℝ)
        hbmaxReal hsupport
  obtain ⟨hspending, hweightRaw, hslackRaw⟩ :=
    expandedNormalized_spendingWeightSlack
      ur xr αr ξr pr sr e
      ((M : ℝ) * (bmax : ℝ))
      (bmax : ℝ) (M : ℝ) σ (ρ : ℝ)
      hsource hx hEF hsupport he0
      hαreal hξreal hsreal hweightsReal
      hαmax0 hk hT ⟨0, hn⟩ ⟨0, hk⟩
      hbmaxReal hupperReal jmax hattainReal
      (le_refl _) hslackSum
      (by simpa [M, σ] using hbudget) hU
  have hsum' :
      (∑ i : Fin (expandedAgentCount n k T),
        (s' i : ℝ)) ≤ σ := by
    have hdivSum :
        (∑ i : Fin (expandedAgentCount n k T),
          (s' i : ℝ)) =
          (∑ i : Fin (expandedAgentCount n k T),
            (s i : ℝ)) / (bmax : ℝ) := by
      simp [s', Finset.sum_div]
    rw [hdivSum]
    exact (div_le_iff₀ hbmaxReal).2 hslackSum
  have hweight' : ∀ i : Fin n, ∀ a : Fin k,
      1 - 2 * (ρ : ℝ) ≤
        (α' (expandedAgentCode n k T
          (Sum.inl (Sum.inl (i, a)))) : ℝ) := by
    intro i a
    have hi := hweightRaw
      (expandedAgentCode n k T
        (Sum.inl (Sum.inl (i, a))))
    have hσsmall' : σ ≤ (ρ : ℝ) / 10000 := by simpa [σ, M] using hσsmall
    simpa [α', Rat.cast_div] using
      (show 1 - 2 * (ρ : ℝ) ≤
        αr (expandedAgentCode n k T
          (Sum.inl (Sum.inl (i, a)))) /
          (bmax : ℝ) by
        linarith [hσsmall',
          (show (0 : ℝ) < (ρ : ℝ) by
            exact_mod_cast hρ)])
  have hspendLower : ∀ i : Fin n, ∀ a : Fin k,
      1 - (ρ : ℝ) ≤
        matchingSpending
          (fun g => (p' g : ℝ)) xr
          (expandedAgentCode n k T
            (Sum.inl (Sum.inl (i, a)))) := by
    intro i a
    simpa [p', Rat.cast_div] using
      (hspending
        (expandedAgentCode n k T
          (Sum.inl (Sum.inl (i, a))))).1
  have hspendUpper : ∀ b,
      matchingSpending (fun g => (p' g : ℝ))
        xr b ≤ 1 := by
    intro b
    simpa [p', Rat.cast_div] using
      (hspending b).2
  have hslack' : ∀ i : Fin n, ∀ a : Fin k,
      (s' (expandedAgentCode n k T
        (Sum.inl (Sum.inl (i, a)))) : ℝ) ≤ σ := by
    intro i a
    simpa [s', Rat.cast_div] using
      hslackRaw
        (expandedAgentCode n k T
          (Sum.inl (Sum.inl (i, a))))
  have hUniversal : ∀ i : Fin n, ∀ a : Fin k,
      bundleMass xr (expandedUniversalSet n k T d)
        (expandedAgentCode n k T
          (Sum.inl (Sum.inl (i, a)))) ≤
        1 / (d : ℝ) + e := by
    intro i a
    exact expandedUniversalMass_le_theta_add_envy
      ur xr e (1 / (d : ℝ)) hx hEF hn hk
      hratio _
  have hidentical' : ∀ g h,
      (∀ a, expandedSquareValueExplicit (d := d)
        ur a g = expandedSquareValueExplicit
          (d := d) ur a h) →
      p' g = p' h := by
    intro g h heq
    exact congrArg (fun z : ℚ => z / bmax)
      (hidentical g h heq)
  have hzero' : ∀ g,
      (∀ a, expandedSquareValueExplicit (d := d)
        ur a g = 0) →
      p' g = 0 := by
    intro g hzero
    simp [p', hzeroExpanded g hzero]
  have hp' : ∀ g, 0 ≤ p' g := by
    intro g
    exact div_nonneg (hp0 g) (le_of_lt hbmax)
  have hξ' : ∀ i, 0 ≤ ξ' i := by
    intro i
    exact div_nonneg (hξ0 i) (le_of_lt hbmax)
  have hs' : ∀ i, 0 ≤ s' i := by
    intro i
    exact div_nonneg (hs0 i) (le_of_lt hbmax)
  have hqM : ∀ g,
      expandedSourceCutoffPriceRat (d := d)
        p' ρ ⟨0, hk⟩ g ≤ M := by
    intro g
    exact (expandedSourceCutoffPriceRat_le_weightBound
      p α bmax M ρ ⟨0, hk⟩ hbmax hp0
      hprice hweights g).2
  obtain ⟨F, Z, hColumn, hCorrection, hHZ⟩ :=
    restrictedHZ_of_expandedRationalNormalizedDual
      hn hk u hsource hzeroSource x hx
      α' ξ' p' s' ρ M σ (1 / (d : ℝ))
      e ζ ⟨0, hk⟩ hsupport' hξ' hp' hs'
      hidentical' hzero' hzeroSource hM hρ
      hρsmall hσ0 (by simpa [σ, M] using hσsmall)
      hζ hρζ hθζ heζ hsum' hweight'
      hspendLower hspendUpper hslack'
      hUniversal hqM hcopyGap
      (by simpa [M] using hcopyBudget)
  exact ⟨F, Z, hColumn, hCorrection, hHZ⟩

end FairDivision.FE.Hardness
