import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerSignedSlotPartition
import FairDivision.Finite.ExactFairness.RecolorWelfare

/-!
# Casting the manuscript's rational slot objective to its real score

The price group arguments use real finite-prefix maxima, while the PPAD
query uses exact rational scores. This module states the elementary cast and
rewrites the valuation term as the existing integral weighted-welfare sum.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- The real price perturbation contributed by an integral signed slotting. -/
noncomputable def spernerSignedSlotPerturbation {n m : ℕ}
    (p : Fin m → ℚ) (S : SpernerSignedSlotAssignment n m) : ℝ :=
  ∑ g : Fin m,
    (((m / n + 1 - (S.slot g).2.2.val : ℕ) : ℝ) * |(p g : ℝ)|)

/-- A finite slot rank's rational coefficient casts to its natural-number
coefficient in the real prefix identity. -/
theorem spernerSignedSlotCoeff_cast {r : ℕ}
    (h : Fin (r + 1)) :
    ((((r + 1 : ℕ) : ℚ) - (h.val : ℚ)) : ℝ) =
      ((r + 1 - h.val : ℕ) : ℝ) := by
  have hle : h.val ≤ r + 1 := by omega
  simp only [Rat.cast_natCast, Nat.cast_sub hle]

/-- The rational flow objective is real weighted welfare plus its signed
slot perturbation. -/
theorem spernerSignedSlotScore_cast_eq_welfare {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (p : Fin m → ℚ) (eps : ℚ)
    (S : SpernerSignedSlotAssignment n m) :
    (spernerSignedSlotScore v alpha p eps S : ℝ) =
      weightedWelfare (fun i g => (v i g : ℝ))
        (fun i => (alpha i : ℝ)) (integralFractional S.allocation) +
      (eps : ℝ) * spernerSignedSlotPerturbation p S := by
  rw [FairDivision.weightedWelfare_integral_sum_items]
  unfold spernerSignedSlotScore spernerSignedSlotPerturbation
  simp only [Rat.cast_sum, Rat.cast_add, Rat.cast_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g _
  rw [spernerSignedMagnitude_cast_abs]
  have hle : (S.slot g).2.2.val ≤ m / n + 1 :=
    Nat.le_of_lt (S.slot g).2.2.isLt
  simp only [Rat.cast_sub, Rat.cast_natCast, Nat.cast_sub hle,
    SpernerSignedSlotAssignment.allocation, mul_assoc]

end FairDivision.FE
