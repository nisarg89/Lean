import BalancedEF1fPO.Proofs.Shared.Verification.Padding.ComputationalPaddingSizeBound
import FairDivision.Markets.FiniteAllocations.AllocationEncoding

/-!
# Output-code size for the FE padding reduction

After deleting dummy items, the projected allocation has exactly one owner
code per original item. Its concrete bit string is at most as long as the
original rational valuation table when the input has agents and items.
The zero-item case is exact. This is an output-length bound, separate from
the running time of constructing the output.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- For positive counts, even the simple unary owner code fits within the
bit cost of the rational input table. -/
theorem allocationBits_length_le_instance {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m) :
    (allocationBits A).length ≤ rationalInstanceBitCost v := by
  rw [allocationBits_length_eq]
  have howner := allocationBitCost_le A
  have htable := tableEntryCost_card_le v
  unfold rationalInstanceBitCost
  omega

/-- A projected allocation from the padded solver has an output bit string
of at most the original instance bit cost. -/
theorem projectedAllocationBits_length_le_input {n m : ℕ}
    (v : Fin n → Fin m → ℚ)
    (B : Allocation n (m + dummyCount n m)) :
    (allocationBits (projectPaddedAllocation B)).length ≤
      rationalInstanceBitCost v :=
  allocationBits_length_le_instance v (projectPaddedAllocation B)

end FairDivision.FE
