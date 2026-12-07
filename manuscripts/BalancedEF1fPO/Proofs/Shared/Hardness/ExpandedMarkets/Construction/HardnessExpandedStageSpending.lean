import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedAdjacentSpending
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessAdjacentMassDrop
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessInterpolationStage

/-!
# Spending over the first actual interpolation stage

The generic positive-variation estimate applies to the expanded market's
explicit high-good mass. This is the first half of the manuscript's
spending synchronization argument. The finite total-slack estimate is kept
as a separate input so that it can be proved once for each path geometry.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The first-stage spending difference is at most the manuscript's
`αmax * (1/T + 3*T*e)` plus twice the stage's total dual slack. -/
theorem expandedPath_firstStage_spendingBound {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (α ξ p s : Fin (expandedAgentCount n k T) → ℝ)
    (e αmax S : ℝ)
    (hx : IsMatchingFractional x)
    (hEF : AdditiveEF e (expandedSquareValueExplicit (d := d) u) x)
    (hsupport : IsMatchingPriceSupport
      (expandedSquareValueExplicit (d := d) u) x α ξ p s)
    (he : 0 ≤ e) (hαnonneg : ∀ i, 0 ≤ α i)
    (hαmax : ∀ i, α i ≤ αmax) (hα : 0 ≤ αmax)
    (hT : 0 < T) (i : Fin n) (a : Fin k)
    (hslacks :
      (∑ t ∈ Finset.range T,
        (s (expandedPathAgentNat n k T i a t) +
          s (expandedPathAgentNat n k T i a (t + 1)))) ≤ 2 * S) :
    |matchingSpending p x (expandedPathAgentNat n k T i a T) -
      matchingSpending p x (expandedPathAgentNat n k T i a 0)| ≤
      αmax * (1 / (T : ℝ) + 3 * (T : ℝ) * e) + 2 * S := by
  classical
  let path : ℕ → Fin (expandedAgentCount n k T) :=
    expandedPathAgentNat n k T i a
  let changed := expandedOriginalGoodSet n k T d (sourceHighSet u i)
  let q : ℕ → ℝ := fun t => bundleMass x changed (path t)
  let b : ℕ → ℝ := fun t => matchingSpending p x (path t)
  let σ : ℕ → ℝ := fun t => s (path t)
  let h : ℝ := 1 / (T : ℝ)
  let K : ℝ := 2 * e * (T : ℝ)
  have hTreal : (0 : ℝ) < T := by exact_mod_cast hT
  have hTne : (T : ℝ) ≠ 0 := ne_of_gt hTreal
  have hh : 0 < h := by dsimp [h]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hq0 : 0 ≤ q 0 :=
    (bundleMass_unitInterval x hx changed (path 0)).1
  have hqT : q T ≤ 1 :=
    (bundleMass_unitInterval x hx changed (path T)).2
  have hdown : ∀ t < T, -K ≤ q (t + 1) - q t := by
    intro t ht
    have hdrop := adjacentMass_drop_bound_of_rowIncrement
      (expandedSquareValueExplicit (d := d) u) x
      (fun j => bundleMass x changed j) e h hEF hh
      (path t) (path (t + 1))
      (fun j => expandedPath_firstStage_increment u x hT i a t ht j)
    have hKidentity : -K = (-2 * e) / h := by
      dsimp [K, h]
      field_simp [hTne]
    simpa only [q, hKidentity] using hdrop
  have hmax (z : ℝ) : max (h * z) 0 = h * max z 0 := by
    by_cases hz : 0 ≤ z
    · rw [max_eq_left (mul_nonneg (le_of_lt hh) hz), max_eq_left hz]
    · have hz' : z ≤ 0 := le_of_lt (lt_of_not_ge hz)
      have hm : h * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hh) hz'
      rw [max_eq_right hm, max_eq_right hz']
      ring
  have hstep : ∀ t < T,
      |b (t + 1) - b t| ≤
        αmax * (e + h * max (q (t + 1) - q t) 0) +
          σ t + σ (t + 1) := by
    intro t ht
    have hraw := expandedPath_firstStage_spendingStep u x α ξ p s
      e αmax hx hEF hsupport he hαnonneg hαmax hT i a t ht
    change |b (t + 1) - b t| ≤
      αmax * (e + max (h * (q (t + 1) - q t)) 0) +
        σ t + σ (t + 1) at hraw
    simpa only [hmax] using hraw
  have hstage := interpolation_spending_stage_le b q σ T e h K αmax S
    (le_of_lt hh) hα hK hq0 hqT hdown hstep hslacks
  have hformula :
      (T : ℝ) * e + h * (1 + (T : ℝ) * K) =
        1 / (T : ℝ) + 3 * (T : ℝ) * e := by
    dsimp [h, K]
    field_simp [hTne]
    ring
  simpa only [b, path, hformula] using hstage

/-- The second-stage spending difference uses the smaller step
`1/(2T)` for the middle-good coordinate. -/
theorem expandedPath_secondStage_spendingBound {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (α ξ p s : Fin (expandedAgentCount n k T) → ℝ)
    (e αmax S : ℝ)
    (hsource : ∀ i g, u i g = 0 ∨ u i g = 1 / 2 ∨ u i g = 1)
    (hx : IsMatchingFractional x)
    (hEF : AdditiveEF e (expandedSquareValueExplicit (d := d) u) x)
    (hsupport : IsMatchingPriceSupport
      (expandedSquareValueExplicit (d := d) u) x α ξ p s)
    (he : 0 ≤ e) (hαnonneg : ∀ i, 0 ≤ α i)
    (hαmax : ∀ i, α i ≤ αmax) (hα : 0 ≤ αmax)
    (hT : 0 < T) (i : Fin n) (a : Fin k)
    (hslacks :
      (∑ t ∈ Finset.range T,
        (s (expandedPathAgentNat n k T i a (T + t)) +
          s (expandedPathAgentNat n k T i a (T + t + 1)))) ≤ 2 * S) :
    |matchingSpending p x (expandedPathAgentNat n k T i a (2 * T)) -
      matchingSpending p x (expandedPathAgentNat n k T i a T)| ≤
      αmax * (1 / ((2 * T : ℕ) : ℝ) + 3 * (T : ℝ) * e) + 2 * S := by
  classical
  let path : ℕ → Fin (expandedAgentCount n k T) :=
    fun t => expandedPathAgentNat n k T i a (T + t)
  let changed := expandedOriginalGoodSet n k T d (sourceMiddleSet u i)
  let q : ℕ → ℝ := fun t => bundleMass x changed (path t)
  let b : ℕ → ℝ := fun t => matchingSpending p x (path t)
  let σ : ℕ → ℝ := fun t => s (path t)
  let h : ℝ := 1 / ((2 * T : ℕ) : ℝ)
  let K : ℝ := 2 * e * ((2 * T : ℕ) : ℝ)
  have hTreal : (0 : ℝ) < T := by exact_mod_cast hT
  have hTne : (T : ℝ) ≠ 0 := ne_of_gt hTreal
  have hdenom : (((2 * T : ℕ) : ℝ)) ≠ 0 := by
    exact_mod_cast (show 2 * T ≠ 0 by omega)
  have hh : 0 < h := by dsimp [h]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hq0 : 0 ≤ q 0 :=
    (bundleMass_unitInterval x hx changed (path 0)).1
  have hqT : q T ≤ 1 :=
    (bundleMass_unitInterval x hx changed (path T)).2
  have hdown : ∀ t < T, -K ≤ q (t + 1) - q t := by
    intro t ht
    have hdrop := adjacentMass_drop_bound_of_rowIncrement
      (expandedSquareValueExplicit (d := d) u) x
      (fun j => bundleMass x changed j) e h hEF hh
      (path t) (path (t + 1))
      (fun j => expandedPath_secondStage_increment u x hsource hT
        i a (T + t) (by omega) (by omega) j)
    have hKidentity : -K = (-2 * e) / h := by
      dsimp [K, h]
      field_simp [hdenom]
    simpa only [q, hKidentity] using hdrop
  have hmax (z : ℝ) : max (h * z) 0 = h * max z 0 := by
    by_cases hz : 0 ≤ z
    · rw [max_eq_left (mul_nonneg (le_of_lt hh) hz), max_eq_left hz]
    · have hz' : z ≤ 0 := le_of_lt (lt_of_not_ge hz)
      have hm : h * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hh) hz'
      rw [max_eq_right hm, max_eq_right hz']
      ring
  have hstep : ∀ t < T,
      |b (t + 1) - b t| ≤
        αmax * (e + h * max (q (t + 1) - q t) 0) +
          σ t + σ (t + 1) := by
    intro t ht
    have hraw := expandedPath_secondStage_spendingStep u x α ξ p s
      e αmax hsource hx hEF hsupport he hαnonneg hαmax hT i a
      (T + t) (by omega) (by omega)
    change |b (t + 1) - b t| ≤
      αmax * (e + max (h * (q (t + 1) - q t)) 0) +
        σ t + σ (t + 1) at hraw
    simpa only [hmax] using hraw
  have hstage := interpolation_spending_stage_le b q σ T e h K αmax S
    (le_of_lt hh) hα hK hq0 hqT hdown hstep hslacks
  have hformula :
      (T : ℝ) * e + h * (1 + (T : ℝ) * K) =
        1 / ((2 * T : ℕ) : ℝ) + 3 * (T : ℝ) * e := by
    dsimp [h, K]
    push_cast
    field_simp [hTne]
    ring
  simpa only [b, path, hformula, add_zero, ← two_mul] using hstage

end FairDivision.FE.Hardness
