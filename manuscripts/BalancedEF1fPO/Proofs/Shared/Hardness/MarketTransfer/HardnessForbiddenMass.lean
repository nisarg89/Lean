import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessAllowedMatching

/-!
# Removing forbidden zero-utility assignments

The manuscript bounds the mass of assignments with zero utility and a
price above the threshold by total supporting-price slack divided by that
threshold. This module isolates the finite sum argument, independently of
the source-market expansion.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Itemwise gap in the matching assignment dual. -/
def matchingDualGap {A : ℕ}
    (w : Fin A → Fin A → ℝ) (α ξ p : Fin A → ℝ)
    (i g : Fin A) : ℝ := ξ i + p g - α i * w i g

/-- Every row slack is the mass-weighted sum of its itemwise dual gaps. -/
theorem matchingSlack_eq_gapSum {A : ℕ}
    (w x : Fin A → Fin A → ℝ)
    (α ξ p s : Fin A → ℝ)
    (hx : IsMatchingFractional x)
    (hsupport : IsMatchingPriceSupport w x α ξ p s)
    (i : Fin A) :
    s i = ∑ g : Fin A, x i g * matchingDualGap w α ξ p i g := by
  have hξ : (∑ g : Fin A, x i g * ξ i) = ξ i := by
    rw [← Finset.sum_mul, hx.2.1 i, one_mul]
  have hv :
      (∑ g : Fin A, x i g * (α i * w i g)) =
        α i * crossValue w x i i := by
    rw [crossValue, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    ring
  have hsum :
      (∑ g : Fin A, x i g * matchingDualGap w α ξ p i g) =
        ξ i + matchingSpending p x i - α i * crossValue w x i i := by
    simp only [matchingDualGap, mul_sub, mul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hξ, hv]
    rfl
  exact (hsupport.2 i).trans hsum.symm

/-- The mass of zero-value assignments with price at least `ρ` is paid for
by the dual slack. No noncomputable optimization result is used here. -/
theorem thresholdForbiddenMass_le_totalSlack {A : ℕ}
    (w x : Fin A → Fin A → ℝ)
    (α ξ p s : Fin A → ℝ)
    (F : Fin A → Fin A → Prop) (ρ : ℝ) [DecidableRel F]
    (hx : IsMatchingFractional x)
    (hsupport : IsMatchingPriceSupport w x α ξ p s)
    (hξ : ∀ i, 0 ≤ ξ i)
    (hF : ∀ i g, F i g → w i g = 0 ∧ ρ ≤ p g) :
    ρ * (∑ i : Fin A, ∑ g : Fin A, if F i g then x i g else 0) ≤
      ∑ i : Fin A, s i := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [matchingSlack_eq_gapSum w x α ξ p s hx hsupport i,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro g _
  have hgap : 0 ≤ matchingDualGap w α ξ p i g := by
    dsimp [matchingDualGap]
    exact sub_nonneg.mpr (hsupport.1 i g)
  by_cases hfg : F i g
  · obtain ⟨hzero, hprice⟩ := hF i g hfg
    simp only [if_pos hfg]
    have hsmall : ρ ≤ matchingDualGap w α ξ p i g := by
      simp [matchingDualGap, hzero]
      linarith [hξ i]
    calc
      ρ * x i g = x i g * ρ := by ring
      _ ≤ x i g * matchingDualGap w α ξ p i g :=
        mul_le_mul_of_nonneg_left hsmall (hx.1 i g)
  · simp only [if_neg hfg, mul_zero]
    exact mul_nonneg (hx.1 i g) hgap

end FairDivision.FE.Hardness
