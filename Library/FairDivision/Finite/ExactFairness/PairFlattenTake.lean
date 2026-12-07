import FairDivision.Finite.ExactFairness.ConsecutivePairing

/-!
# Initial pairs and initial flattened vertices
-/

set_option autoImplicit false

namespace FairDivision

/-- Taking `k` pairs and flattening takes the first `2k` vertices
of the flattened complete pair list. -/
theorem flattenPairs_take {α : Type*}
    (pairs : List (α × α)) (k : Nat) :
    flattenPairs (pairs.take k) = (flattenPairs pairs).take (2 * k) := by
  induction pairs generalizing k with
  | nil => simp [flattenPairs]
  | cons q qs ih =>
      cases k with
      | zero => simp [flattenPairs]
      | succ k =>
          change q.1 :: q.2 :: flattenPairs (qs.take k) =
            (q.1 :: q.2 :: flattenPairs qs).take (2 * (k + 1))
          have heq : 2 * (k + 1) = Nat.succ (Nat.succ (2 * k)) := by omega
          rw [heq]
          simp [ih]

end FairDivision
