import FairDivision.Finite.ExactFairness.PairColorPrefixCount

/-!
# Color balance in an initial segment of a consecutively paired list
-/

set_option autoImplicit false

namespace FairDivision

/-- If the first `2k` entries of a list are covered by its consecutive
pairs, each color occurs exactly `k` times among those entries. -/
theorem consecutivePairing_prefix_countP_mem {α : Type*} [DecidableEq α]
    (C : Finset α) (xs : List α)
    (hpair : ∀ q ∈ (consecutivePairing xs).1,
      (q.1 ∈ C) ↔ (q.2 ∉ C))
    (k : ℕ) (hk : 2 * k ≤ xs.length) :
    (xs.take (2 * k)).countP (· ∈ C) = k := by
  let pairs := (consecutivePairing xs).1
  let rem := (consecutivePairing xs).2
  have hlen : 2 * pairs.length + rem.toList.length = xs.length := by
    simpa [pairs, rem] using consecutivePairing_length xs
  have hrem : rem.toList.length ≤ 1 := Option.length_toList_le
  have hkp : k ≤ pairs.length := by omega
  have hflatlen : 2 * k ≤ (flattenPairs pairs).length := by
    rw [flattenPairs_length]
    omega
  have hxs : flattenPairs pairs ++ rem.toList = xs := by
    simpa [pairs, rem] using flatten_consecutivePairing xs
  rw [← hxs, List.take_append_of_le_length hflatlen]
  exact flattenPairs_prefix_countP_mem C pairs hpair k hkp

/-- The complementary color has the same count. -/
theorem consecutivePairing_prefix_countP_not_mem {α : Type*} [DecidableEq α]
    (C : Finset α) (xs : List α)
    (hpair : ∀ q ∈ (consecutivePairing xs).1,
      (q.1 ∈ C) ↔ (q.2 ∉ C))
    (k : ℕ) (hk : 2 * k ≤ xs.length) :
    (xs.take (2 * k)).countP (· ∉ C) = k := by
  let pairs := (consecutivePairing xs).1
  let rem := (consecutivePairing xs).2
  have hlen : 2 * pairs.length + rem.toList.length = xs.length := by
    simpa [pairs, rem] using consecutivePairing_length xs
  have hrem : rem.toList.length ≤ 1 := Option.length_toList_le
  have hkp : k ≤ pairs.length := by omega
  have hflatlen : 2 * k ≤ (flattenPairs pairs).length := by
    rw [flattenPairs_length]
    omega
  have hxs : flattenPairs pairs ++ rem.toList = xs := by
    simpa [pairs, rem] using flatten_consecutivePairing xs
  rw [← hxs, List.take_append_of_le_length hflatlen]
  exact flattenPairs_prefix_countP_not_mem C pairs hpair k hkp

/-- For any prefix length, each color takes at most `k` of the
first `2k` entries. -/
theorem consecutivePairing_prefix_countP_mem_le {α : Type*}
    [DecidableEq α] (C : Finset α) (xs : List α)
    (hpair : ∀ q ∈ (consecutivePairing xs).1,
      (q.1 ∈ C) ↔ (q.2 ∉ C)) (k : ℕ) :
    (xs.take (2 * k)).countP (· ∈ C) ≤ k := by
  by_cases hk : 2 * k ≤ xs.length
  · rw [consecutivePairing_prefix_countP_mem C xs hpair k hk]
  · have hxs := flatten_consecutivePairing xs
    have hcount : xs.countP (· ∈ C) =
        (consecutivePairing xs).1.length +
          (consecutivePairing xs).2.toList.countP (· ∈ C) := by
      calc
        xs.countP (· ∈ C) =
            (flattenPairs (consecutivePairing xs).1 ++
              (consecutivePairing xs).2.toList).countP (· ∈ C) :=
          congrArg (List.countP (· ∈ C)) hxs.symm
        _ = _ := by
          rw [List.countP_append, flattenPairs_countP_mem C _ hpair]
    have hrem : (consecutivePairing xs).2.toList.length ≤ 1 :=
      Option.length_toList_le
    have hremcount :
        (consecutivePairing xs).2.toList.countP (· ∈ C) ≤
          (consecutivePairing xs).2.toList.length :=
      List.countP_le_length
    have hlen := consecutivePairing_length xs
    rw [List.take_of_length_le (Nat.le_of_lt (Nat.lt_of_not_ge hk))]
    omega

/-- The unselected color also takes at most `k` of the first
`2k` entries. -/
theorem consecutivePairing_prefix_countP_not_mem_le {α : Type*}
    [DecidableEq α] (C : Finset α) (xs : List α)
    (hpair : ∀ q ∈ (consecutivePairing xs).1,
      (q.1 ∈ C) ↔ (q.2 ∉ C)) (k : ℕ) :
    (xs.take (2 * k)).countP (· ∉ C) ≤ k := by
  by_cases hk : 2 * k ≤ xs.length
  · rw [consecutivePairing_prefix_countP_not_mem C xs hpair k hk]
  · have hxs := flatten_consecutivePairing xs
    have hcount : xs.countP (· ∉ C) =
        (consecutivePairing xs).1.length +
          (consecutivePairing xs).2.toList.countP (· ∉ C) := by
      calc
        xs.countP (· ∉ C) =
            (flattenPairs (consecutivePairing xs).1 ++
              (consecutivePairing xs).2.toList).countP (· ∉ C) :=
          congrArg (List.countP (· ∉ C)) hxs.symm
        _ = _ := by
          rw [List.countP_append, flattenPairs_countP_not_mem C _ hpair]
    have hrem : (consecutivePairing xs).2.toList.length ≤ 1 :=
      Option.length_toList_le
    have hremcount :
        (consecutivePairing xs).2.toList.countP (· ∉ C) ≤
          (consecutivePairing xs).2.toList.length :=
      List.countP_le_length
    have hlen := consecutivePairing_length xs
    rw [List.take_of_length_le (Nat.le_of_lt (Nat.lt_of_not_ge hk))]
    omega

end FairDivision
