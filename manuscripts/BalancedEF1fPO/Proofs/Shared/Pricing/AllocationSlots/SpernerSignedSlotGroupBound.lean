import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerSignedSlotPriceGroups
import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerSlotPrefixUpper

/-!
# The ranked-slot upper bound within one signed price group

The manuscript's unit slot capacities make the rank map injective within
one agent/sign group. The already checked generic ranked-prefix inequality
therefore bounds its price contribution by the group's prefix potential.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- Every feasible group's rank-weighted magnitude is bounded by the sum
of its finite prefix maxima. -/
theorem spernerSignedSlot_group_price_le_prefixes {n m : ℕ}
    (p : Fin m → ℚ) (S : SpernerSignedSlotAssignment n m)
    (hS : S.Feasible p) (i : Fin n) (b : Bool) :
    (∑ g ∈ spernerSignedSlotItems S i b,
      (((m / n + 1 - (S.slot g).2.2.val : ℕ) : ℝ) * |(p g : ℝ)|)) ≤
      ∑ t ∈ Finset.range (m / n + 1),
        finitePrefixBest (fun g => |(p g : ℝ)|)
          (spernerSignedSlotItems S i b) (t + 1) := by
  exact slotRank_weighted_sum_le_prefixes
    (fun g => |(p g : ℝ)|) (spernerSignedSlotItems S i b)
    (fun g => (S.slot g).2.2)
    (spernerSignedSlotRank_injOn S p hS i b)

end FairDivision.FE
