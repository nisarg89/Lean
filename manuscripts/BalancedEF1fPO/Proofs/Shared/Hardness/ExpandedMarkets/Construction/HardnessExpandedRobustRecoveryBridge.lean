import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedRestrictedHZRecovery
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedNormalizedMarket
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedForbiddenMassBound
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedDualPriceCap
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryParameters
import Mathlib.Tactic

/-!
# From a normalized robust expanded-market dual to source HZ

This assembles the manuscript's price normalization, near-unit
spending, forbidden-mass bound, copy-count budget, and supported
source-allocation completion. The input dual is the one selected by
the expanded common-improvement lemma; this bridge exposes the exact
numerical hypotheses that the fixed-parameter construction must supply.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open FairDivision.Finite

/-- The normalized robust dual and the manuscript's copy/accuracy
inequalities produce a restricted approximate HZ equilibrium of the
source market. -/
theorem exists_restrictedHZ_of_expandedNormalizedDual
    {n k T d : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hT : 0 < T)
    (u : Fin n → Fin n → ℝ)
    (hsource : ∀ i g,
      u i g = 0 ∨ u i g = 1 / 2 ∨ u i g = 1)
    (hzeroSource : ∃ g : Fin n, ∀ i, u i g = 0)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (hx : IsMatchingFractional x)
    (α ξ p s : Fin (expandedAgentCount n k T) → ℝ)
    (e M σ ρ ζ bmax : ℝ)
    (hEF : AdditiveEF e
      (expandedSquareValueExplicit (d := d) u) x)
    (he0 : 0 ≤ e)
    (hα0 : ∀ i, 0 ≤ α i)
    (hξ0 : ∀ i, 0 ≤ ξ i)
    (hp0 : ∀ g, 0 ≤ p g)
    (hs0 : ∀ i, 0 ≤ s i)
    (hsupport : IsMatchingPriceSupport
      (expandedSquareValueExplicit (d := d) u)
      x α ξ p s)
    (hidentical : ∀ g h,
      (∀ a, expandedSquareValueExplicit (d := d) u a g =
        expandedSquareValueExplicit (d := d) u a h) →
      p g = p h)
    (hzeroExpanded : ∀ g,
      (∀ a, expandedSquareValueExplicit (d := d) u a g = 0) →
      p g = 0)
    (hprice : ∀ m, (∀ i, α i ≤ m) → ∀ g, p g ≤ m)
    (hbmax : 0 < bmax)
    (hupper : ∀ i, matchingSpending p x i ≤ bmax)
    (jmax : Fin (expandedAgentCount n k T))
    (hattain : matchingSpending p x jmax = bmax)
    (hweights : ∀ i, α i ≤ M * bmax)
    (hslackSum : (∑ i : Fin (expandedAgentCount n k T), s i) ≤
      σ * bmax)
    (hM : 1 ≤ M)
    (hσ0 : 0 ≤ σ)
    (hρ : 0 < ρ) (hρsmall : ρ ≤ 1 / 100)
    (hσsmall : σ ≤ ρ / 10000)
    (hζ : 0 < ζ)
    (hρζ : ρ ≤ ζ / 100)
    (hθζ : 1 / (d : ℝ) ≤ ζ / 100)
    (heζ : e ≤ ζ / 100)
    (hbudget :
      2 * M * (2 / (T : ℝ) + 6 * (T : ℝ) * e + 2 * e) +
        8 * σ ≤ ρ)
    (hcopyGap : interpolationCount n T + 1 < k)
    (hcopyBudget :
      100 * M * (2 * (n : ℝ) + 1) *
        ((interpolationCount n T : ℝ) + 1) ≤
          ζ * (k : ℝ))
    (hratio : (universalGoodCount n k d : ℝ) ≤
      (n * k : ℝ) * (1 / (d : ℝ)))
    (hU : ∀ i,
      crossValue (expandedSquareValueExplicit (d := d) u)
        x i i ≤ 1)
    (c₀ : Fin k) :
    ∃ Z : Fin n → Fin n → ℝ,
      IsRestrictedApproxHZ ζ u Z
        (expandedSourceCutoffPrice (d := d)
          (fun g => p g / bmax) ρ c₀) := by
  classical
  let α' : Fin (expandedAgentCount n k T) → ℝ :=
    fun i => α i / bmax
  let ξ' : Fin (expandedAgentCount n k T) → ℝ :=
    fun i => ξ i / bmax
  let p' : Fin (expandedAgentCount n k T) → ℝ :=
    fun g => p g / bmax
  let s' : Fin (expandedAgentCount n k T) → ℝ :=
    fun i => s i / bmax
  have hsupport' : IsMatchingPriceSupport
      (expandedSquareValueExplicit (d := d) u)
      x α' ξ' p' s' := by
    exact matchingPriceSupport_div _ x α ξ p s bmax
      hbmax hsupport
  have hξ' : ∀ i, 0 ≤ ξ' i :=
    fun i => div_nonneg (hξ0 i) (le_of_lt hbmax)
  have hp' : ∀ g, 0 ≤ p' g :=
    fun g => div_nonneg (hp0 g) (le_of_lt hbmax)
  have hs' : ∀ i, 0 ≤ s' i :=
    fun i => div_nonneg (hs0 i) (le_of_lt hbmax)
  have hαmax0 : 0 ≤ M * bmax := by positivity
  obtain ⟨hspending, hweight, hslack⟩ :=
    expandedNormalized_spendingWeightSlack
      u x α ξ p s e (M * bmax) bmax M σ ρ
      hsource hx hEF hsupport he0 hα0 hξ0 hs0
      hweights hαmax0 hk hT
      ⟨0, hn⟩ ⟨0, hk⟩ hbmax hupper jmax hattain
      (le_refl _) hslackSum hbudget hU
  have hsum' : (∑ i : Fin (expandedAgentCount n k T),
      s' i) ≤ σ := by
    rw [show (∑ i : Fin (expandedAgentCount n k T), s' i) =
      (∑ i : Fin (expandedAgentCount n k T), s i) / bmax
      from matchingSlackSum_div s bmax]
    exact (div_le_iff₀ hbmax).2 hslackSum
  have hsumSmall : (∑ i : Fin (expandedAgentCount n k T),
      s' i) ≤ ρ / 10000 := le_trans hsum' hσsmall
  have hB1 : expandedForbiddenMass (d := d) u x p' ρ ≤ 1 :=
    expandedForbiddenMass_le_one_of_slackBudget
      u x α' ξ' p' s' ρ hρ hx hsupport' hξ'
      hsumSmall
  have hu0 : ∀ i g, 0 ≤ u i g := by
    intro i g
    rcases hsource i g with h | h | h
    · rw [h]
    · rw [h]; norm_num
    · rw [h]; norm_num
  have hu1 : ∀ i g, u i g ≤ 1 := by
    intro i g
    rcases hsource i g with h | h | h
    · rw [h]; norm_num
    · rw [h]; norm_num
    · rw [h]
  have hB0 : 0 ≤ expandedForbiddenMass (d := d) u x p' ρ := by
    unfold expandedForbiddenMass
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro g _
    split_ifs
    · exact hx.1 i g
    · rfl
  have hkreal : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hcopyReal :
      ((interpolationCount n T + 1 : ℕ) : ℝ) <
        (k : ℝ) := by exact_mod_cast hcopyGap
  have hgap : (interpolationCount n T : ℝ) +
      expandedForbiddenMass (d := d) u x p' ρ < k := by
    push_cast at hcopyReal
    linarith
  have hidentical' : ∀ g h,
      (∀ a, expandedSquareValueExplicit (d := d) u a g =
        expandedSquareValueExplicit (d := d) u a h) →
      p' g = p' h := by
    intro g h heq
    exact congrArg (fun z : ℝ => z / bmax)
      (hidentical g h heq)
  have hzero' : ∀ g,
      (∀ a, expandedSquareValueExplicit (d := d) u a g = 0) →
      p' g = 0 := by
    intro g hzero
    simp [p', hzeroExpanded g hzero]
  have hqM : ∀ g,
      expandedSourceCutoffPrice (d := d) p' ρ c₀ g ≤ M := by
    intro g
    exact expandedSourceCutoffPrice_le_of_weightBound
      p α bmax M ρ c₀ hbmax hp0 hprice hweights g
  have herror :
      M * (2 * (n : ℝ) + 1) *
        (((interpolationCount n T : ℝ) +
          expandedForbiddenMass (d := d) u x p' ρ) / k) ≤ ζ ∧
      5 * ρ + 1 / (d : ℝ) + e +
        2 * n *
          (((interpolationCount n T : ℝ) +
            expandedForbiddenMass (d := d) u x p' ρ) / k) ≤ ζ := by
    exact expandedSourceRecovery_errorBudget
      n (interpolationCount n T)
      (expandedForbiddenMass (d := d) u x p' ρ)
      k M ζ ρ (1 / (d : ℝ)) e
      (by positivity) (by positivity) hB0 hB1
      hkreal hM hζ hcopyBudget hρζ hθζ heζ
  have hweight' : ∀ i : Fin n, ∀ a : Fin k,
      1 - 2 * ρ ≤
        α' (expandedAgentCode n k T
          (Sum.inl (Sum.inl (i, a)))) := by
    intro i a
    have h := hweight
      (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a))))
    linarith [hσsmall, hρ]
  have hspendLower : ∀ i : Fin n, ∀ a : Fin k,
      1 - ρ ≤ matchingSpending p' x
        (expandedAgentCode n k T
          (Sum.inl (Sum.inl (i, a)))) := by
    intro i a
    exact (hspending _).1
  have hspendUpper : ∀ b, matchingSpending p' x b ≤ 1 :=
    fun b => (hspending b).2
  have hUniversal : ∀ i : Fin n, ∀ a : Fin k,
      bundleMass x (expandedUniversalSet n k T d)
        (expandedAgentCode n k T
          (Sum.inl (Sum.inl (i, a)))) ≤
        1 / (d : ℝ) + e := by
    intro i a
    exact expandedUniversalMass_le_theta_add_envy
      u x e (1 / (d : ℝ)) hx hEF hn hk hratio _
  exact exists_expandedRestrictedApproxHZ
    u x α' ξ' p' s' ρ σ (1 / (d : ℝ)) e M ζ c₀
    hx hsupport' hp' hu0 hu1 hidentical' hzero'
    hzeroSource hk hgap hρ hρsmall hσ0 hσsmall
    (by linarith : 0 ≤ M) hqM hweight' hspendLower
    hspendUpper (fun i a=>hslack _) hUniversal herror.1 herror.2

end FairDivision.FE.Hardness
