import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedRobustRecoveryBridge
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedRawDual
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessShiftFairness
import Mathlib.Tactic

/-!
# Source HZ equilibrium from a robust expanded FE allocation

This joins the actual minimal-price common-improvement dual selected
from a robust expanded allocation to the normalized recovery bridge.
The remaining numerical assumptions are the manuscript's fixed
parameter inequalities; the source promise and the output relation
are explicit.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open FairDivision.Finite

/-- Under the manuscript's displayed accuracy and copy-count
inequalities, any robust fair allocation of the expanded market
produces a restricted approximate HZ equilibrium of its source. -/
theorem exists_restrictedHZ_of_expandedRobustAllocation
    {n k T d : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hd : 0 < d)
    (hdiv : d ∣ k) (hT : 0 < T) (hTtwo : 2 * T ≤ k)
    (u : Fin n → Fin n → ℝ)
    (hsource : ∀ i g,
      u i g = 0 ∨ u i g = 1 / 2 ∨ u i g = 1)
    (hclasses : SourceClassCovered u)
    (hzeroSource : ∃ g : Fin n, ∀ i, u i g = 0)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (hx : IsMatchingFractional x)
    (e c ρ ζ : ℝ)
    (hEF : AdditiveEF e
      (expandedSquareValueExplicit (d := d) u) x)
    (he0 : 0 ≤ e) (hesmall : e ≤ 1 / 1200)
    (hc0 : 0 ≤ c) (hcsmall : c ≤ (1 / 24 : ℝ) / 2)
    (hθsmall : 1 / (d : ℝ) ≤ 1 / 1200)
    (hrobust :
      commonGainSup (expandedSquareValueExplicit (d := d) u) x ≤
        c / (expandedAgentCount n k T : ℝ))
    (hρ : 0 < ρ) (hρsmall : ρ ≤ 1 / 100)
    (hσsmall : (144 * (d : ℝ) * c) ≤ ρ / 10000)
    (hζ : 0 < ζ)
    (hρζ : ρ ≤ ζ / 100)
    (hθζ : 1 / (d : ℝ) ≤ ζ / 100)
    (heζ : e ≤ ζ / 100)
    (hbudget :
      2 * (144 * (d : ℝ)) *
        (2 / (T : ℝ) + 6 * (T : ℝ) * e + 2 * e) +
        8 * (144 * (d : ℝ) * c) ≤ ρ)
    (hcopyGap : interpolationCount n T + 1 < k)
    (hcopyBudget :
      100 * (144 * (d : ℝ)) *
        (2 * (n : ℝ) + 1) *
        ((interpolationCount n T : ℝ) + 1) ≤
          ζ * (k : ℝ)) :
    ∃ q : Fin n → ℝ,
      ∃ Z : Fin n → Fin n → ℝ,
        IsRestrictedApproxHZ ζ u Z q := by
  obtain ⟨α, ξ, p, s, bmax, jmax, imax,
      hα0, _hαsum, hξ0, hp0, hsupport,
      hs0, hsum, hidentical, hzeroExpanded,
      hprice, hbmax, hupper, hattain,
      hαmax, hrecip, hbound⟩ :=
    exists_expandedRawDual_of_robust hn hk hd hdiv hTtwo
      u hsource hclasses x hx e c hEF he0 hesmall
      hθsmall hcsmall hrobust
  let M : ℝ := 144 * (d : ℝ)
  let σ : ℝ := M * c
  have hdreal : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hdenom : (0 : ℝ) < 24 * d := by positivity
  have hbound' : α imax ≤ M * bmax := by
    have hrewrite : (1 / 24 : ℝ) * (1 / (d : ℝ)) *
        α imax = α imax / (24 * (d : ℝ)) := by ring
    rw [hrewrite] at hbound
    have hmul := (div_le_iff₀ hdenom).1 hbound
    dsimp [M]
    nlinarith [hmul]
  have hweights : ∀ i, α i ≤ M * bmax :=
    fun i => (hαmax i).trans hbound'
  have hA : 0 < expandedAgentCount n k T := by
    unfold expandedAgentCount
    have hcopy : 0 < 2 * k * n :=
      Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hk) hn
    omega
  have hAre : (0 : ℝ) < expandedAgentCount n k T :=
    Nat.cast_pos.mpr hA
  have hslackSum :
      (∑ i : Fin (expandedAgentCount n k T), s i) ≤
        σ * bmax := by
    have hrecipBound :
        1 / (expandedAgentCount n k T : ℝ) ≤
          M * bmax := hrecip.trans hbound'
    calc
      (∑ i : Fin (expandedAgentCount n k T), s i) ≤
          c / (expandedAgentCount n k T : ℝ) := hsum
      _ = c * (1 / (expandedAgentCount n k T : ℝ)) := by ring
      _ ≤ c * (M * bmax) :=
        mul_le_mul_of_nonneg_left hrecipBound hc0
      _ = σ * bmax := by ring
  have hratio : (universalGoodCount n k d : ℝ) ≤
      (n * k : ℝ) * (1 / (d : ℝ)) := by
    rw [universalGoodCount_ratio n k d hd hdiv]
    have heq : (n * k : ℝ) / d =
        (n * k : ℝ) * (1 / (d : ℝ)) := by ring
    exact le_of_eq heq
  have hU : ∀ i,
      crossValue (expandedSquareValueExplicit (d := d) u)
        x i i ≤ 1 := by
    intro i
    have hw : ∀ a g,
        0 ≤ expandedSquareValueExplicit (d := d) u a g ∧
        expandedSquareValueExplicit (d := d) u a g ≤ 1 :=
      fun a g => expandedValue_unitBounds (k := k) (T := T) (d := d) u hsource
        ((expandedAgentCode n k T).symm a)
        ((expandedGoodCode n k T d).symm g)
    exact (crossValue_unit_interval
      (expandedSquareValueExplicit (d := d) u)
      x hw hx i i).2
  have hM : 1 ≤ M := by
    dsimp [M]
    have hdOne : 1 ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  have hσ0 : 0 ≤ σ := by
    dsimp [σ, M]
    positivity
  obtain ⟨Z, hHZ⟩ :=
    exists_restrictedHZ_of_expandedNormalizedDual
      hn hk hT u hsource hzeroSource x hx
      α ξ p s e M σ ρ ζ bmax hEF he0
      hα0 hξ0 hp0 hs0 hsupport hidentical
      hzeroExpanded hprice hbmax hupper jmax hattain
      hweights hslackSum hM hσ0 hρ hρsmall hσsmall
      hζ hρζ hθζ heζ hbudget hcopyGap hcopyBudget
      hratio hU ⟨0, hk⟩
  exact ⟨expandedSourceCutoffPrice (d := d)
    (fun g => p g / bmax) ρ ⟨0, hk⟩, Z, hHZ⟩

end FairDivision.FE.Hardness
