import FairDivision.Finite.ExactFairness.ConsecutivePairing

/-!
# Indexing the flattened list of pairs

The entries at positions `2k` and `2k+1` are the two endpoints of
pair `k`.
-/

set_option autoImplicit false

namespace FairDivision

private theorem flattenPairs_get_left_aux {α : Type*} (pairs : List (α × α))
    (k : Nat) (hk : k < pairs.length) :
    (flattenPairs pairs)[2*k]'(by rw [flattenPairs_length]; omega) =
      (pairs[k]'hk).1 := by
  induction pairs generalizing k with
  | nil => simp at hk
  | cons q qs ih =>
      cases k with
      | zero => simp [flattenPairs]
      | succ k =>
          have hk' : k < qs.length := by simpa using hk
          change ([q.1, q.2] ++ flattenPairs qs)[2 * (k + 1)]'(by
            simp [flattenPairs_length]; omega) =
            (qs[k]'hk').1
          rw [List.getElem_append_right (by simp; omega)]
          have heq : 2 * (k + 1) - [q.1, q.2].length = 2 * k := by
            simp
            omega
          simpa only [heq] using ih k hk'

private theorem flattenPairs_get_right_aux {α : Type*} (pairs : List (α × α))
    (k : Nat) (hk : k < pairs.length) :
    (flattenPairs pairs)[2*k+1]'(by rw [flattenPairs_length]; omega) =
      (pairs[k]'hk).2 := by
  induction pairs generalizing k with
  | nil => simp at hk
  | cons q qs ih =>
      cases k with
      | zero => simp [flattenPairs]
      | succ k =>
          have hk' : k < qs.length := by simpa using hk
          change ([q.1, q.2] ++ flattenPairs qs)[2 * (k + 1) + 1]'(by
            simp [flattenPairs_length]; omega) =
            (qs[k]'hk').2
          rw [List.getElem_append_right (by simp; omega)]
          have heq : 2 * (k + 1) + 1 - [q.1, q.2].length = 2 * k + 1 := by
            simp
            omega
          simpa only [heq] using ih k hk' 

/-- The even-position entry is the first endpoint. -/
theorem flattenPairs_get_left {α : Type*} (pairs : List (α × α))
    (k : Fin pairs.length) :
    (flattenPairs pairs)[2*k.val]'(by rw [flattenPairs_length]; omega) =
      (pairs[k.val]'k.isLt).1 :=
  flattenPairs_get_left_aux pairs k.val k.isLt

/-- The odd-position entry is the second endpoint. -/
theorem flattenPairs_get_right {α : Type*} (pairs : List (α × α))
    (k : Fin pairs.length) :
    (flattenPairs pairs)[2*k.val+1]'(by rw [flattenPairs_length]; omega) =
      (pairs[k.val]'k.isLt).2 :=
  flattenPairs_get_right_aux pairs k.val k.isLt

end FairDivision
