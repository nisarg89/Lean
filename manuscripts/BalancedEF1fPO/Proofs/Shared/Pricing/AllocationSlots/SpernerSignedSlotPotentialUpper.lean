import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerSignedSlotGroupBound
import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerSignedSlotScoreCast

/-!
# Every feasible signed-slot price score is bounded by the prefix potential

This is the forward direction of the manuscript's ranked-flow identity.
It combines Mathlib's finite fiber partition, the generic ranked-prefix
inequality, and the exact price-sign grouping. The welfare term cancels
identically after casting the rational flow objective into reals.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- The sum of the two sign-group prefix envelopes is exactly the signed
price-prefix potential of the projected bundle. -/
theorem spernerSignedSlot_group_prefixes_eq_signedPotential {n m : ℕ}
    (p : Fin m → ℚ) (S : SpernerSignedSlotAssignment n m)
    (hS : S.Feasible p) (i : Fin n) :
    (∑ b : Bool, ∑ t ∈ Finset.range (m / n + 1),
      finitePrefixBest (fun g => |(p g : ℝ)|)
        (spernerSignedSlotItems S i b) (t + 1)) =
      signedPrefixPotential (fun g => (p g : ℝ))
        (bundle S.allocation i) (m / n) := by
  rw [signedPrefixPotential_eq_sign_groups]
  simp only [Fintype.sum_bool]
  rw [spernerSignedSlotItems_true_eq_nonneg S p hS i,
    spernerSignedSlotItems_false_eq_neg S p hS i]
  rw [← Finset.sum_add_distrib]

/-- A feasible integral signed-slot assignment contributes no more price
score than the manuscript's signed-prefix potential. -/
theorem spernerSignedSlotPerturbation_le_pricePrefixPotential {n m : ℕ}
    (p : Fin m → ℚ) (S : SpernerSignedSlotAssignment n m)
    (hS : S.Feasible p) :
    spernerSignedSlotPerturbation p S ≤
      pricePrefixPotential (fun g => (p g : ℝ)) S.allocation := by
  unfold spernerSignedSlotPerturbation pricePrefixPotential
  rw [spernerSignedSlot_sum_by_group S]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro i _
  calc
    (∑ b : Bool, ∑ g ∈ spernerSignedSlotItems S i b,
        (((m / n + 1 - (S.slot g).2.2.val : ℕ) : ℝ) * |(p g : ℝ)|)) ≤
      ∑ b : Bool, ∑ t ∈ Finset.range (m / n + 1),
        finitePrefixBest (fun g => |(p g : ℝ)|)
          (spernerSignedSlotItems S i b) (t + 1) := by
        apply Finset.sum_le_sum
        intro b _
        exact spernerSignedSlot_group_price_le_prefixes p S hS i b
    _ = signedPrefixPotential (fun g => (p g : ℝ))
          (bundle S.allocation i) (m / n) :=
      spernerSignedSlot_group_prefixes_eq_signedPotential p S hS i

/-- The rational signed-slot score is at most the real perturbed score
of its projected allocation whenever the perturbation is nonnegative. -/
theorem spernerSignedSlotScore_cast_le_balancedScore {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (p : Fin m → ℚ) (eps : ℚ) (heps : 0 ≤ eps)
    (S : SpernerSignedSlotAssignment n m) (hS : S.Feasible p) :
    (spernerSignedSlotScore v alpha p eps S : ℝ) ≤
      balancedScore (fun i g => (v i g : ℝ))
        (fun i => (alpha i : ℝ)) (fun g => (p g : ℝ))
        (eps : ℝ) S.allocation := by
  rw [spernerSignedSlotScore_cast_eq_welfare]
  unfold balancedScore
  have hepsReal : (0 : ℝ) ≤ (eps : ℝ) := by exact_mod_cast heps
  exact add_le_add_right
    (mul_le_mul_of_nonneg_left
      (spernerSignedSlotPerturbation_le_pricePrefixPotential p S hS)
      hepsReal) _

end FairDivision.FE
