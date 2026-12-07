import FairDivision.Finite.ExactFairness.PairFlattenTake
import FairDivision.Finite.ExactFairness.PairColorCounts

/-!
# Every complete price-pair prefix has equal color counts
-/

set_option autoImplicit false

namespace FairDivision

/-- The first `2k` endpoints of a list of opposite-colored pairs
contain exactly `k` selected vertices. -/
theorem flattenPairs_prefix_countP_mem {α : Type*} [DecidableEq α]
    (C : Finset α) (pairs : List (α × α))
    (hpair : ∀ q ∈ pairs, (q.1 ∈ C) ↔ (q.2 ∉ C))
    (k : ℕ) (hk : k ≤ pairs.length) :
    ((flattenPairs pairs).take (2 * k)).countP (· ∈ C) = k := by
  rw [← flattenPairs_take]
  have hprefix : ∀ q ∈ pairs.take k, (q.1 ∈ C) ↔ (q.2 ∉ C) := by
    intro q hq
    exact hpair q (List.mem_of_mem_take hq)
  rw [flattenPairs_countP_mem C (pairs.take k) hprefix]
  exact List.length_take_of_le hk

/-- The same prefix contains exactly `k` unselected vertices. -/
theorem flattenPairs_prefix_countP_not_mem {α : Type*} [DecidableEq α]
    (C : Finset α) (pairs : List (α × α))
    (hpair : ∀ q ∈ pairs, (q.1 ∈ C) ↔ (q.2 ∉ C))
    (k : ℕ) (hk : k ≤ pairs.length) :
    ((flattenPairs pairs).take (2 * k)).countP (· ∉ C) = k := by
  rw [← flattenPairs_take]
  have hprefix : ∀ q ∈ pairs.take k, (q.1 ∈ C) ↔ (q.2 ∉ C) := by
    intro q hq
    exact hpair q (List.mem_of_mem_take hq)
  rw [flattenPairs_countP_not_mem C (pairs.take k) hprefix]
  exact List.length_take_of_le hk

end FairDivision
