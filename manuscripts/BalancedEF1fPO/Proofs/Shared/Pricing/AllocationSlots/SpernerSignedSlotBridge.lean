import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerSignedSlotPotentialExact

/-!
# Exact signed-slot / balanced-score bridge

The manuscript's flow objective equals the perturbed balanced-allocation
score after optimizing the rank of each item within its fixed agent/sign
bundle. The forward bound and sorted-rank realization are proved separately;
nonnegative `eps` is the one numerical condition needed for the bound.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- The canonical sorted slotting has exactly the score of the balanced
allocation from which it was constructed. -/
theorem spernerSortedSlotScore_cast_eq_balancedScore {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (p : Fin m → ℚ) (eps : ℚ)
    (B : Allocation n m) (hB : IsBalanced B) :
    (spernerSignedSlotScore v alpha p eps
      (spernerSortedSlotAssignment p B hB) : ℝ) =
      balancedScore (fun i g => (v i g : ℝ))
        (fun i => (alpha i : ℝ)) (fun g => (p g : ℝ))
        (eps : ℝ) B := by
  rw [spernerSignedSlotScore_cast_eq_welfare]
  rw [spernerSortedSlotAssignment_allocation,
    spernerSortedSlotPerturbation_eq_pricePrefixPotential]
  rfl

/-- The exact ranked-slot/prefix bridge used by the rational FE label query.
This removes the previously explicit combinatorial hypothesis from that
query whenever its perturbation parameter is nonnegative. -/
theorem spernerSlotPrefixBridge_of_nonneg {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (p : Fin m → ℚ) (eps : ℚ) (heps : 0 ≤ eps) :
    SpernerSlotPrefixBridge v alpha p eps := by
  constructor
  · intro S hS
    exact spernerSignedSlotScore_cast_le_balancedScore
      v alpha p eps heps S hS
  · intro B hB
    refine ⟨spernerSortedSlotAssignment p B hB,
      spernerSortedSlotAssignment_feasible p B hB,
      spernerSortedSlotAssignment_allocation p B hB, ?_⟩
    rw [spernerSortedSlotScore_cast_eq_balancedScore v alpha p eps B hB]

end FairDivision.FE
