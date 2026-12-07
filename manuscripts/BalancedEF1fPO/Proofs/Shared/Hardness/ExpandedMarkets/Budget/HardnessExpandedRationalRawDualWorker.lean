import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalExpandedDual
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedPositiveSpending
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedOriginalUtility
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedCopiedPrices
import Mathlib.Tactic

/-!
# Positive rational expenditure scale from an exact copied-market dual

The exact common-LP answer has rational prices and a rational largest
expenditure.  The manuscript's universal-good argument supplies strict
positivity and the weight-to-expenditure comparison.  This module keeps
the rational expenditure witness for the later price normalization and
answer map.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open RationalCommonLP

/-- Rational spending casts to the manuscript's real spending. -/
theorem expandedSpendingRat_cast {A : ℕ}
    (p : Fin A → ℚ)
    (x : Fin A → Fin A → ℚ) (i : Fin A) :
    (spendingRat p x i : ℝ) =
      matchingSpending
        (fun g => (p g : ℝ))
        (fun a g => (x a g : ℝ)) i := by
  simp [spendingRat, matchingSpending, Rat.cast_sum, Rat.cast_mul]

/-- Apply the manuscript expenditure argument to a specified common dual.
This shared worker also applies to the dual exposed by the physical parser. -/
theorem expandedRationalRawDual_of_givenCommonDual
    {n k T d : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hd : 0 < d)
    (hdiv : d ∣ k) (hT : 2 * T ≤ k)
    (u : Fin n → Fin n → ℚ)
    (hsource : ∀ i g,
      (u i g : ℝ) = 0 ∨
      (u i g : ℝ) = 1 / 2 ∨
      (u i g : ℝ) = 1)
    (hclasses : SourceClassCovered
      (fun i g => (u i g : ℝ)))
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℚ)
    (hx : IsMatchingFractional
      (fun a g => (x a g : ℝ)))
    (e c : ℝ)
    (hEF : AdditiveEF e
      (expandedSquareValueExplicit (d := d)
        (fun i g => (u i g : ℝ)))
      (fun a g => (x a g : ℝ)))
    (he0 : 0 ≤ e) (hesmall : e ≤ 1 / 1200)
    (hθsmall : 1 / (d : ℝ) ≤ 1 / 1200)
    (hc : c ≤ (1 / 24 : ℝ) / 2)
    (hrobust :
      commonGainSup
        (expandedSquareValueExplicit (d := d)
          (fun i g => (u i g : ℝ)))
        (fun a g => (x a g : ℝ)) ≤
      c / (expandedAgentCount n k T : ℝ))
    (α ξ p s : Fin (expandedAgentCount n k T) → ℚ)
    (hα : ∀ i, 0 ≤ α i) (hαsum : (∑ i, α i) = 1)
    (hξ : ∀ i, 0 ≤ ξ i) (hp : ∀ g, 0 ≤ p g)
    (hsupport : IsMatchingPriceSupport
      (expandedSquareValueExplicit (d := d) (fun i g => (u i g : ℝ)))
      (fun a g => (x a g : ℝ))
      (fun i => (α i : ℝ)) (fun i => (ξ i : ℝ))
      (fun g => (p g : ℝ)) (fun i => (s i : ℝ)))
    (hsnonneg : ∀ i, 0 ≤ s i)
    (hsum : ((∑ i, s i : ℚ) : ℝ) =
      commonGainSup (expandedSquareValueExplicit (d := d) (fun i g => (u i g : ℝ)))
        (fun a g => (x a g : ℝ)))
    (hidentical : ∀ g h,
      (∀ a, expandedSquareValueExplicit (d := d) (fun i j => (u i j : ℝ)) a g =
        expandedSquareValueExplicit (d := d) (fun i j => (u i j : ℝ)) a h) → p g = p h)
    (hzero : ∀ g,
      (∀ a, expandedSquareValueExplicit (d := d) (fun i j => (u i j : ℝ)) a g = 0) → p g = 0)
    (hprice : ∀ m : ℚ, (∀ i, α i ≤ m) → ∀ g, p g ≤ m) :
    ∃ bmax : ℚ,
    ∃ jmax imax : Fin (expandedAgentCount n k T),
      (∀ i, 0 ≤ α i) ∧ (∑ i, α i) = 1 ∧
      (∀ i, 0 ≤ ξ i) ∧ (∀ g, 0 ≤ p g) ∧
      IsMatchingPriceSupport
        (expandedSquareValueExplicit (d := d)
          (fun i g => (u i g : ℝ)))
        (fun a g => (x a g : ℝ))
        (fun i => (α i : ℝ))
        (fun i => (ξ i : ℝ))
        (fun g => (p g : ℝ))
        (fun i => (s i : ℝ)) ∧
      (∀ i, 0 ≤ s i) ∧
      ((∑ i, s i : ℚ) : ℝ) ≤
        c / (expandedAgentCount n k T : ℝ) ∧
      (∀ g h,
        (∀ a, expandedSquareValueExplicit (d := d)
          (fun i j => (u i j : ℝ)) a g =
          expandedSquareValueExplicit (d := d)
            (fun i j => (u i j : ℝ)) a h) →
        p g = p h) ∧
      (∀ g,
        (∀ a, expandedSquareValueExplicit (d := d)
          (fun i j => (u i j : ℝ)) a g = 0) →
        p g = 0) ∧
      (∀ m : ℚ, (∀ i, α i ≤ m) → ∀ g, p g ≤ m) ∧
      0 < bmax ∧
      (∀ i, spendingRat p x i ≤ bmax) ∧
      spendingRat p x jmax = bmax ∧
      (∀ i, α i ≤ α imax) ∧
      1 / (expandedAgentCount n k T : ℝ) ≤ (α imax : ℝ) ∧
      (1 / 24 : ℝ) * (1 / (d : ℝ)) * (α imax : ℝ) ≤
        6 * (bmax : ℝ) := by
  let ur : Fin n → Fin n → ℝ := fun i g => (u i g : ℝ)
  let xr : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ :=
    fun a g => (x a g : ℝ)
  let αr : Fin (expandedAgentCount n k T) → ℝ :=
    fun i => (α i : ℝ)
  let ξr : Fin (expandedAgentCount n k T) → ℝ :=
    fun i => (ξ i : ℝ)
  let pr : Fin (expandedAgentCount n k T) → ℝ :=
    fun g => (p g : ℝ)
  let sr : Fin (expandedAgentCount n k T) → ℝ :=
    fun i => (s i : ℝ)
  have hA : 0 < expandedAgentCount n k T := by
    unfold expandedAgentCount
    have hcopy : 0 < 2 * k * n :=
      Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hk) hn
    omega
  have hAreal : (0 : ℝ) < expandedAgentCount n k T :=
    Nat.cast_pos.mpr hA
  have hratio : (universalGoodCount n k d : ℝ) ≤
      (n * k : ℝ) * (1 / (d : ℝ)) := by
    rw [universalGoodCount_ratio n k d hd hdiv]
    have heq : (n * k : ℝ) / d =
        (n * k : ℝ) * (1 / (d : ℝ)) := by ring
    exact le_of_eq heq
  have hgap (a : Fin (expandedAgentCount n k T)) :
      crossValue (expandedSquareValueExplicit (d := d) ur)
        xr a a ≤ 1 - (1 / 24 : ℝ) :=
    expandedUtilityGap_of_sourceClasses ur xr e
      (1 / (d : ℝ)) hx hEF hsource hn hk
      (by positivity) he0 hratio hθsmall hesmall
      hclasses a
  have hcommon : ∀ g ∈ expandedUniversalSet n k T d,
      ∀ h ∈ expandedUniversalSet n k T d,
      pr g = pr h := by
    have hidenticalReal : ∀ g h,
        (∀ a, expandedSquareValueExplicit (d := d) ur a g =
          expandedSquareValueExplicit (d := d) ur a h) →
        pr g = pr h := by
      intro g h hcols
      exact congrArg (fun v : ℚ => (v : ℝ))
        (hidentical g h hcols)
    have hzeroReal : ∀ g,
        (∀ a, expandedSquareValueExplicit (d := d) ur a g = 0) →
        pr g = 0 := by
      intro g hzeroCol
      have h := hzero g hzeroCol
      change (p g : ℝ) = 0
      exact_mod_cast h
    exact (expandedNormalizedPrices ur pr
      hidenticalReal hzeroReal).1
  have hsumLe : (∑ i, sr i) ≤
      c / (expandedAgentCount n k T : ℝ) := by
    have hcast : ((∑ i, s i : ℚ) : ℝ) = ∑ i, sr i := by
      simp [sr, Rat.cast_sum]
    rw [hcast] at hsum
    exact hsum.le.trans hrobust
  have hsumSmall : (∑ i, sr i) ≤
      (1 / 24 : ℝ) /
        (2 * (expandedAgentCount n k T : ℝ)) := by
    calc
      _ ≤ c / (expandedAgentCount n k T : ℝ) := hsumLe
      _ ≤ ((1 / 24 : ℝ) / 2) /
          (expandedAgentCount n k T : ℝ) :=
        div_le_div_of_nonneg_right hc (le_of_lt hAreal)
      _ = (1 / 24 : ℝ) /
          (2 * (expandedAgentCount n k T : ℝ)) := by ring
  have hαr : ∀ i, 0 ≤ αr i := by
    intro i
    change (0 : ℝ) ≤ (α i : ℝ)
    exact_mod_cast hα i
  have hαsumr : (∑ i, αr i) = 1 := by
    change (∑ i, (α i : ℝ)) = 1
    exact_mod_cast hαsum
  have hpr : ∀ g, 0 ≤ pr g := by
    intro g
    change (0 : ℝ) ≤ (p g : ℝ)
    exact_mod_cast hp g
  have hsr : ∀ i, 0 ≤ sr i := by
    intro i
    change (0 : ℝ) ≤ (s i : ℝ)
    exact_mod_cast hsnonneg i
  obtain ⟨bmaxReal, jmax, imax, hbposReal,
    hbupperReal, hattainReal, himax,
    hrecip, hbound⟩ :=
    exists_expandedPositiveMaxSpending hn hk hd hdiv hT
      ur xr αr ξr pr sr hx hαr hαsumr hpr
      hsupport hsr hcommon (1 / 24 : ℝ)
      (by norm_num) hgap hsumSmall
  let bmax : ℚ := spendingRat p x jmax
  have hbcast : (bmax : ℝ) = bmaxReal := by
    calc
      (bmax : ℝ) = matchingSpending pr xr jmax := by
        exact expandedSpendingRat_cast p x jmax
      _ = bmaxReal := hattainReal
  have hbpos : 0 < bmax := by
    have hreal : (0 : ℝ) < (bmax : ℝ) := by
      rw [hbcast]
      exact hbposReal
    exact_mod_cast hreal
  have hbupper : ∀ i, spendingRat p x i ≤ bmax := by
    intro i
    have hi := hbupperReal i
    rw [← expandedSpendingRat_cast p x i, ← hbcast] at hi
    exact_mod_cast hi
  refine ⟨bmax, jmax, imax,
    hα, hαsum, hξ, hp, hsupport, hsnonneg,
    ?_, hidentical, hzero, hprice,
    hbpos, hbupper, rfl, ?_, hrecip, ?_⟩
  · simpa [sr, Rat.cast_sum] using hsumLe
  · intro i
    have hreal : (α i : ℝ) ≤ (α imax : ℝ) := himax i
    exact_mod_cast hreal
  · simpa only [hbcast] using hbound

end FairDivision.FE.Hardness
