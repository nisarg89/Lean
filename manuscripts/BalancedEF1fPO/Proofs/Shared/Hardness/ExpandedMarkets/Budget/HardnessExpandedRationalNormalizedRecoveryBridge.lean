import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalTwoLPHZBridge
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedForbiddenMassBound
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryParameters
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedOriginalUtility
import Mathlib.Tactic

/-!
# Numerical bridge for the exact rational source answer

A normalized rational supporting dual, with the copied-market
spending and slack estimates, has forbidden mass at most one.  The
paper's copy-count inequalities then provide the gap and accuracy
budget required by the two exact source LPs.  The conclusion names
the actual matrices decoded from those LP replies.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open FairDivision.Finite
open RationalPathMove
open RationalColumnFill
open SourceColumnLP
open SourceTwoLP
open SupportCorrectionLP

/-- The normalized rational dual and the paper's numerical margins
produce an exact rational two-LP source answer satisfying restricted
approximate HZ. -/
theorem restrictedHZ_of_expandedRationalNormalizedDual
    {n k T d : ℕ}
    (hn : 0 < n) (hk : 0 < k)
    (u : Fin n → Fin n → ℚ)
    (hsource : ∀ i g,
      (u i g : ℝ) = 0 ∨
      (u i g : ℝ) = 1 / 2 ∨
      (u i g : ℝ) = 1)
    (hzeroSource : ∃ g : Fin n, ∀ i, u i g = 0)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℚ)
    (hx : IsMatchingFractional
      (fun a g => (x a g : ℝ)))
    (α ξ p s : Fin (expandedAgentCount n k T) → ℚ)
    (ρ M : ℚ) (σ θ e ζ : ℝ) (c₀ : Fin k)
    (hsupport : IsMatchingPriceSupport
      (expandedSquareValueExplicit (d := d)
        (fun i g => (u i g : ℝ)))
      (fun a g => (x a g : ℝ))
      (fun i => (α i : ℝ))
      (fun i => (ξ i : ℝ))
      (fun g => (p g : ℝ))
      (fun i => (s i : ℝ)))
    (hξ0 : ∀ i, 0 ≤ ξ i)
    (hp0 : ∀ g, 0 ≤ p g)
    (hs0 : ∀ i, 0 ≤ s i)
    (hidentical : ∀ g h,
      (∀ a, expandedSquareValueExplicit (d := d)
        (fun i j => (u i j : ℝ)) a g =
        expandedSquareValueExplicit (d := d)
          (fun i j => (u i j : ℝ)) a h) →
      p g = p h)
    (hzeroExpanded : ∀ g,
      (∀ a, expandedSquareValueExplicit (d := d)
        (fun i j => (u i j : ℝ)) a g = 0) →
      p g = 0)
    (hzero : ∃ g : Fin n, ∀ i, u i g = 0)
    (hM : 1 ≤ M)
    (hρ : 0 < ρ) (hρsmall : (ρ : ℝ) ≤ 1 / 100)
    (hσ0 : 0 ≤ σ)
    (hσsmall : σ ≤ (ρ : ℝ) / 10000)
    (hζ : 0 < ζ)
    (hρζ : (ρ : ℝ) ≤ ζ / 100)
    (hθζ : θ ≤ ζ / 100)
    (heζ : e ≤ ζ / 100)
    (hB : (∑ i : Fin (expandedAgentCount n k T),
      (s i : ℝ)) ≤ σ)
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
    (hqM : ∀ g,
      expandedSourceCutoffPriceRat (d := d) p ρ c₀ g ≤ M)
    (hcopyGap : interpolationCount n T + 1 < k)
    (hcopyBudget :
      100 * (M : ℝ) * (2 * (n : ℝ) + 1) *
        ((interpolationCount n T : ℝ) + 1) ≤
          ζ * (k : ℝ)) :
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
  let ur : Fin n → Fin n → ℝ :=
    fun i g => (u i g : ℝ)
  let xr : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ :=
    fun a g => (x a g : ℝ)
  let pr : Fin (expandedAgentCount n k T) → ℝ :=
    fun g => (p g : ℝ)
  let αr : Fin (expandedAgentCount n k T) → ℝ :=
    fun i => (α i : ℝ)
  let ξr : Fin (expandedAgentCount n k T) → ℝ :=
    fun i => (ξ i : ℝ)
  let sr : Fin (expandedAgentCount n k T) → ℝ :=
    fun i => (s i : ℝ)
  have hρreal : (0 : ℝ) < (ρ : ℝ) := by
    exact_mod_cast hρ
  have hξreal : ∀ i, 0 ≤ ξr i := by
    intro i
    change (0 : ℝ) ≤ (ξ i : ℝ)
    exact_mod_cast hξ0 i
  have hpreal : ∀ g, 0 ≤ pr g := by
    intro g
    change (0 : ℝ) ≤ (p g : ℝ)
    exact_mod_cast hp0 g
  have hsumSmall : (∑ i, sr i) ≤ (ρ : ℝ) / 10000 :=
    hB.trans hσsmall
  have hB1 :
      expandedForbiddenMass (d := d) ur xr pr (ρ : ℝ) ≤ 1 :=
    expandedForbiddenMass_le_one_of_slackBudget
      ur xr αr ξr pr sr (ρ : ℝ) hρreal hx
      hsupport hξreal hsumSmall
  have hu0 : ∀ i g, 0 ≤ ur i g := by
    intro i g
    change (0 : ℝ) ≤ (u i g : ℝ)
    rcases hsource i g with h | h | h
    · rw [h]
    · rw [h]; norm_num
    · rw [h]; norm_num
  have hu1 : ∀ i g, ur i g ≤ 1 := by
    intro i g
    change (u i g : ℝ) ≤ 1
    rcases hsource i g with h | h | h
    · rw [h]; norm_num
    · rw [h]; norm_num
    · rw [h]
  have hB0 :
      0 ≤ expandedForbiddenMass (d := d)
        ur xr pr (ρ : ℝ) := by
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
        (k : ℝ) := by
    exact_mod_cast hcopyGap
  have hgap : (interpolationCount n T : ℝ) +
      expandedForbiddenMass (d := d)
        ur xr pr (ρ : ℝ) < k := by
    push_cast at hcopyReal
    linarith
  have herror :
      (M : ℝ) * (2 * (n : ℝ) + 1) *
        (((interpolationCount n T : ℝ) +
          expandedForbiddenMass (d := d)
            ur xr pr (ρ : ℝ)) / k) ≤ ζ ∧
      5 * (ρ : ℝ) + θ + e +
        2 * n *
          (((interpolationCount n T : ℝ) +
            expandedForbiddenMass (d := d)
              ur xr pr (ρ : ℝ)) / k) ≤ ζ := by
    exact expandedSourceRecovery_errorBudget
      n (interpolationCount n T)
      (expandedForbiddenMass (d := d)
        ur xr pr (ρ : ℝ))
      k (M : ℝ) ζ (ρ : ℝ) θ e
      (by positivity) (by positivity) hB0 hB1
      hkreal (by exact_mod_cast hM) hζ
      hcopyBudget hρζ hθζ heζ
  have hqMReal : ∀ g,
      (expandedSourceCutoffPriceRat
        (d := d) p ρ c₀ g : ℝ) ≤ (M : ℝ) := by
    intro g
    exact_mod_cast hqM g
  exact restrictedHZ_of_expandedRationalTwoLP
    u x α ξ p s ρ M σ θ e ζ c₀ hx hsupport
    hpreal hu0 hu1
    (by
      intro g h heq
      exact_mod_cast hidentical g h heq)
    (by
      intro g hg
      exact_mod_cast hzeroExpanded g hg)
    hzero hk hgap hρreal hρsmall hσ0 hσsmall
    (by exact_mod_cast (show (0 : ℚ) ≤ M from
      le_trans (by norm_num) hM))
    hqM hweight hspendLower hspendUpper
    hslack hUniversal herror.1 herror.2

end FairDivision.FE.Hardness
