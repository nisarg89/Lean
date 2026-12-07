import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonDualPriceCap
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalValue
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedDualPriceCap
import Mathlib.Tactic

/-!
# Exact rational supporting prices for the copied FE market

The expanded utility table is rational.  The actual exact common-gain
LP reply therefore gives rational weights, potentials, prices, and
slacks.  Its real interpretation satisfies the support and normalization
assumptions of the manuscript's recovery proof.  Identical copied
columns and globally zero columns retain the paper's price conventions.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open RationalCommonLP

/-- The deterministic exact common-LP reply yields a rational expanded
market dual with the paper's real properties. -/
theorem exists_expandedRationalCommonDual
    {n k T d : ℕ} (hn : 0 < n) (hk : 0 < k)
    (u : Fin n → Fin n → ℚ)
    (hsource : ∀ i g,
      (u i g : ℝ) = 0 ∨
      (u i g : ℝ) = 1 / 2 ∨
      (u i g : ℝ) = 1)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℚ)
    (hx : IsMatchingFractional
      (fun a g => (x a g : ℝ))) :
    ∃ α ξ p s : Fin (expandedAgentCount n k T) → ℚ,
      (∀ i, 0 ≤ α i) ∧
      (∑ i, α i) = 1 ∧
      (∀ i, 0 ≤ ξ i) ∧
      (∀ g, 0 ≤ p g) ∧
      IsMatchingPriceSupport
        (expandedSquareValueExplicit (d := d)
          (fun i g => (u i g : ℝ)))
        (fun a g => (x a g : ℝ))
        (fun i => (α i : ℝ))
        (fun i => (ξ i : ℝ))
        (fun g => (p g : ℝ))
        (fun i => (s i : ℝ)) ∧
      (∀ i, 0 ≤ s i) ∧
      ((∑ i, s i : ℚ) : ℝ) =
        commonGainSup
          (expandedSquareValueExplicit (d := d)
            (fun i g => (u i g : ℝ)))
          (fun a g => (x a g : ℝ)) ∧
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
      (∀ m : ℚ, (∀ i, α i ≤ m) → ∀ g, p g ≤ m) := by
  have hA : 0 < expandedAgentCount n k T := by
    unfold expandedAgentCount
    have hcopy : 0 < 2 * k * n :=
      Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hk) hn
    omega
  let w : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℚ :=
    expandedSquareValueRatExplicit (d := d) u
  have hw : ∀ i g, 0 ≤ (w i g : ℝ) ∧
      (w i g : ℝ) ≤ 1 := by
    intro i g
    rw [show (w i g : ℝ) =
      expandedSquareValueExplicit (d := d)
        (fun a b => (u a b : ℝ)) i g from
      expandedSquareValueRatExplicit_cast (d := d) u i g]
    exact expandedValue_unitBounds
      (fun a b => (u a b : ℝ)) hsource
      ((expandedAgentCode n k T).symm i)
      ((expandedGoodCode n k T d).symm g)
  obtain ⟨α, ξ, p, s, hα, hαsum, hξ, hp,
    hsupport, hsnonneg, hsum,
    hidentical, hzero, hprice⟩ :=
    exists_rational_commonDual_withPriceCap hA w x hw hx
  have hwCast :
      (fun a g => (w a g : ℝ)) =
        expandedSquareValueExplicit (d := d)
          (fun i g => (u i g : ℝ)) := by
    funext a g
    exact expandedSquareValueRatExplicit_cast (d := d) u a g
  refine ⟨α, ξ, p, s, hα, hαsum, hξ, hp,
    ?_, hsnonneg, ?_, ?_, ?_, hprice⟩
  · simpa only [hwCast] using hsupport
  · simpa only [hwCast] using hsum
  · intro g h hcols
    apply hidentical g h
    intro a
    have hEq := hcols a
    rw [← expandedSquareValueRatExplicit_cast (d := d) u a g,
      ← expandedSquareValueRatExplicit_cast (d := d) u a h] at hEq
    exact_mod_cast hEq
  · intro g hzeroCol
    apply hzero g
    intro a
    have h := hzeroCol a
    rw [← expandedSquareValueRatExplicit_cast (d := d) u a g] at h
    exact_mod_cast h

end FairDivision.FE.Hardness
