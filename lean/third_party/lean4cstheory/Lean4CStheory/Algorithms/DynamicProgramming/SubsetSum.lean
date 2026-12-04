import Lean4CStheory.Asymptotics.BigO
import Lean4CStheory.Time
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

namespace Lean4CStheory.Algorithms.DynamicProgramming
namespace SubsetSum

open Lean4CStheory.Asymptotics
open Lean4CStheory.Time

/-!
# Subset Sum by Dynamic Programming

Given nonnegative integers `xs` and a bound `T`, `maxSubsetSum T xs` returns the
largest sum at most `T` obtainable from a sublist of `xs`. The Boolean function
`hasSubsetSum T xs` asks whether the bound itself is obtainable.

The algorithm stores a Boolean table with one entry for each sum from `0` to
`T`. Processing an item constructs a fresh row from the previous row. This
makes 0/1 usage explicit: every lookup sees the table before the item was added.

The recorded running time is at most `(xs.length + 1) * (T + 1)`. Thus the
algorithm is pseudo-polynomial in `T`, and linear in the list length when `T`
is fixed.

## Reading the proofs

- `constructor` separates the two parts of an `And` or `Iff` goal.
- `rintro` introduces hypotheses and immediately unpacks their witnesses.
- `refine` supplies the known parts of a result and leaves `?_` as a new goal.
- `rw` applies named equalities, while `simp` performs routine simplification.
- `omega` closes elementary arithmetic goals over natural numbers.
-/

/-! ## Algorithm -/

/-- The initial table records that only the empty sum `0` is reachable. -/
def initTable (T : Nat) : Array Bool :=
  (Array.replicate (T + 1) false).set! 0 true

/--
Process one item by constructing the next row from the previous row.

Entry `t` remains true if it was already true. When `x ≤ t`, it also becomes
true if `t - x` was reachable before processing `x`.
-/
def updateTable (x T : Nat) (table : Array Bool) : TimeM (Array Bool) :=
  -- `Array.ofFn` asks for the value at every valid index `i : Fin (T + 1)`.
  -- A `Fin` value packages a natural number with a proof that it is in range.
  -- `i.1` extracts that number, so beginners can mentally read `i.1` simply as `i`.
  -- `table[i.1]!` reads the Boolean stored at index `i.1`; the postfix `!` is
  -- part of the array-indexing notation, not Boolean negation. Here `true` means
  -- that sum `i.1` was reachable before adding `x`, and `false` means it was not.
  -- After every item has been processed, `table[t]!` tells us whether sum `t`
  -- is reachable from the complete input list.
  tick (Array.ofFn fun i : Fin (T + 1) =>
    table[i.1]! || if x ≤ i.1 then table[i.1 - x]! else false) (T + 1)

/-- Build the reachability table for all items. -/
def buildTable (T : Nat) : List Nat → TimeM (Array Bool)
  | [] => TimeM.pure (initTable T)
  | x :: xs => do
      -- First solve the tail, then extend its table with the head item `x`.
      let table ← buildTable T xs
      updateTable x T table

/-- Scan a table downward and return its largest true index. -/
def bestSum (table : Array Bool) : Nat → TimeM Nat
  | 0 => tick 0
  | t + 1 => do
      -- Charge for inspecting one cell. Stop at the first true cell found.
      let _ ← tick ()
      if table[t + 1]! then
        TimeM.pure (t + 1)
      else
        bestSum table t

/-- Return the largest reachable subset sum that does not exceed `T`. -/
def maxSubsetSum (T : Nat) (xs : List Nat) : TimeM Nat := do
  let table ← buildTable T xs
  bestSum table T

/-- Decide whether some sublist sums exactly to `T`. -/
def hasSubsetSum (T : Nat) (xs : List Nat) : TimeM Bool := do
  let answer ← maxSubsetSum T xs
  TimeM.pure (answer == T)

/-! ## Executable examples -/

#guard (maxSubsetSum 0 []).ret = 0
#guard (hasSubsetSum 0 []).ret = true
#guard (hasSubsetSum 5 []).ret = false
#guard (maxSubsetSum 6 [1, 4, 5]).ret = 6
#guard (maxSubsetSum 5 [4, 7]).ret = 4
#guard (hasSubsetSum 6 [1, 4, 5]).ret = true
#guard (hasSubsetSum 5 [4, 7]).ret = false
#guard (maxSubsetSum 6 [3]).ret = 3
#guard (maxSubsetSum 6 [3, 3]).ret = 6
#guard (maxSubsetSum 3 [0, 3]).ret = 3

/-! ## Specification -/

/-- A sum is reachable when some sublist of the input has that sum. -/
def Reachable (xs : List Nat) (t : Nat) : Prop :=
  ∃ ys : List Nat, ys.Sublist xs ∧ ys.sum = t

/-- A table correctly records every reachable sum through `T`. -/
def TableCorrect (xs : List Nat) (T : Nat) (table : Array Bool) : Prop :=
  table.size = T + 1 ∧
    ∀ t : Nat, t ≤ T → (table[t]! = true ↔ Reachable xs t)

/-- An answer is reachable and no larger reachable sum is at most `T`. -/
def IsOptimal (xs : List Nat) (T answer : Nat) : Prop :=
  answer ≤ T ∧ Reachable xs answer ∧
    ∀ s : Nat, answer < s → s ≤ T → ¬ Reachable xs s

/-! ## Reachable sums -/

/-- The empty sublist witnesses that zero is always reachable. -/
lemma reachable_zero (xs : List Nat) : Reachable xs 0 := by
  exact ⟨[], List.nil_sublist xs, by simp⟩

/-- A sum reachable without the head remains reachable after adding the head. -/
lemma reachable_cons_of_reachable
    (x : Nat) (xs : List Nat) (t : Nat) (h : Reachable xs t) :
    Reachable (x :: xs) t := by
  obtain ⟨ys, hsub, hsum⟩ := h
  exact ⟨ys, hsub.cons x, hsum⟩

/-- Reachability after adding an item follows the subset-sum recurrence. -/
lemma reachable_cons_iff (x : Nat) (xs : List Nat) (t : Nat) :
    Reachable (x :: xs) t ↔
      Reachable xs t ∨ (x ≤ t ∧ Reachable xs (t - x)) := by
  -- An `↔` is proved by showing each implication separately.
  constructor
  · rintro ⟨ys, hsub, hsum⟩
    -- A sublist of `x :: xs` either skips `x` (`cons`) or keeps it (`cons_cons`).
    cases hsub with
    | @cons _ _ _ htail =>
        -- Skipping `x` means the same sum was already reachable from `xs`.
        exact Or.inl ⟨_, htail, hsum⟩
    | @cons_cons _ _ _ htail =>
        -- Keeping `x` leaves a sublist whose sum must be `t - x`.
        right
        have hx : x ≤ t := by
          rw [← hsum]
          simp
        refine ⟨hx, _, htail, ?_⟩
        simp only [List.sum_cons] at hsum
        omega
  -- Conversely, turn either side of the recurrence into a witness sublist.
  · rintro (h | ⟨hx, ys, hsub, hsum⟩)
    · exact reachable_cons_of_reachable x xs t h
    · refine ⟨x :: ys, hsub.cons_cons x, ?_⟩
      simp [hsum, Nat.add_sub_of_le hx]

/-! ## Table correctness -/

/-- The initial table correctly represents the empty input. -/
lemma initTable_correct (T : Nat) : TableCorrect [] T (initTable T) := by
  -- `TableCorrect` is a conjunction: first prove the size, then every entry.
  constructor
  · simp [initTable]
  · intro t ht
    -- With no items, index zero is true and every positive index is false.
    cases t with
    | zero => simp [initTable, Reachable]
    | succ t =>
        have hlt : t + 1 < T + 1 := Nat.succ_lt_succ ht
        simp [initTable, Reachable, hlt]

/-- The updated table has exactly one entry for each sum through `T`. -/
lemma updateTable_size (x T : Nat) (table : Array Bool) :
    (updateTable x T table).ret.size = T + 1 := by
  simp [updateTable]

/-- An updated entry is the direct Boolean form of the subset-sum recurrence. -/
lemma updateTable_get
    (x T : Nat) (table : Array Bool) (t : Nat) (ht : t ≤ T) :
    (updateTable x T table).ret[t]! =
      (table[t]! || if x ≤ t then table[t - x]! else false) := by
  have hlt : t < T + 1 := Nat.lt_succ_of_le ht
  simp [updateTable, hlt]

/-- Processing one item preserves the meaning of the reachability table. -/
lemma updateTable_correct
    (x : Nat) {xs : List Nat} {T : Nat} {table : Array Bool}
    (hcorrect : TableCorrect xs T table) :
    TableCorrect (x :: xs) T (updateTable x T table).ret := by
  -- Keep the entrywise meaning `htable`; the old size is not needed below.
  obtain ⟨_, htable⟩ := hcorrect
  -- The new goal is again a size fact followed by an entrywise fact.
  refine ⟨updateTable_size x T table, ?_⟩
  intro t ht
  -- Reveal the Boolean recurrence at the chosen index `t`.
  rw [updateTable_get x T table t ht]
  by_cases hx : x ≤ t
  -- If `x` fits, both alternatives in the recurrence are possible.
  · simp only [if_pos hx, Bool.or_eq_true]
    -- Translate the two Boolean entries using correctness of the old table.
    rw [htable t ht, htable (t - x) (le_trans (Nat.sub_le t x) ht)]
    simpa only [hx, true_and] using (reachable_cons_iff x xs t).symm
  -- If `x` is too large, the new entry is just the old entry.
  · rw [if_neg hx, Bool.or_false, htable t ht, reachable_cons_iff]
    simp only [hx, false_and, or_false]

/-- The recursively constructed table is correct for the complete input. -/
theorem buildTable_correct (T : Nat) (xs : List Nat) :
    TableCorrect xs T (buildTable T xs).ret := by
  -- The recursive program and proof follow the same list structure.
  induction xs with
  | nil => simpa [buildTable] using initTable_correct T
  | cons x xs ih =>
      -- The induction hypothesis proves the tail table correct; one update adds `x`.
      simpa [buildTable] using updateTable_correct x ih

/-! ## Extracting the optimum -/

/-- Scanning a correct table returns its largest reachable index. -/
lemma bestSum_optimal
    (xs : List Nat) (T : Nat) (table : Array Bool)
    (hcorrect : TableCorrect xs T table) :
    IsOptimal xs T (bestSum table T).ret := by
  obtain ⟨_, htable⟩ := hcorrect
  -- Strengthen the claim to every smaller scan bound `t ≤ T` so induction applies.
  have hscan : ∀ t : Nat, t ≤ T → IsOptimal xs t (bestSum table t).ret := by
    intro t
    induction t with
    | zero =>
        -- At bound zero, zero is reachable and no larger admissible sum exists.
        intro _
        refine ⟨le_rfl, reachable_zero xs, ?_⟩
        intro s hs _
        omega
    | succ t ih =>
        intro ht
        -- Split on the same table lookup performed by `bestSum`.
        by_cases hreachable : table[t + 1]!
        -- A true top entry is immediately the largest possible answer.
        · simp only [bestSum, hreachable, if_pos, TimeM.ret_pure,
            TimeM.ret_bind, IsOptimal]
          refine ⟨le_rfl, (htable (t + 1) ht).mp hreachable, ?_⟩
          intro s hs _
          omega
        -- Otherwise recurse below `t + 1`; this cell cannot be an omitted answer.
        · have hopt := ih (Nat.le_trans (Nat.le_succ t) ht)
          have hnotReachable : ¬ Reachable xs (t + 1) := by
            intro h
            exact hreachable ((htable (t + 1) ht).mpr h)
          simp only [bestSum, hreachable, TimeM.ret_bind]
          refine ⟨hopt.1.trans (Nat.le_succ t), hopt.2.1, ?_⟩
          intro s hsAnswer hsBound
          -- Any larger candidate is either this rejected cell or at most `t`.
          by_cases hs : s = t + 1
          · simpa only [hs] using hnotReachable
          · exact hopt.2.2 s hsAnswer (by omega)
  exact hscan T le_rfl

/-- `maxSubsetSum` returns the largest reachable sum that does not exceed `T`. -/
theorem maxSubsetSum_correct (T : Nat) (xs : List Nat) :
    IsOptimal xs T (maxSubsetSum T xs).ret := by
  -- Compose correctness of table construction with correctness of the scan.
  simpa [maxSubsetSum] using
    bestSum_optimal xs T (buildTable T xs).ret (buildTable_correct T xs)

/-- The decision result is true exactly when the target sum is reachable. -/
theorem hasSubsetSum_correct (T : Nat) (xs : List Nat) :
    (hasSubsetSum T xs).ret = true ↔ Reachable xs T := by
  have hopt := maxSubsetSum_correct T xs
  -- Unfold the returned Boolean and rewrite Boolean equality as ordinary equality.
  change ((maxSubsetSum T xs).ret == T) = true ↔ Reachable xs T
  rw [beq_iff_eq]
  constructor
  · intro h
    simpa only [h] using hopt.2.1
  · intro hreachable
    -- If `T` is reachable, maximality rules out any strictly smaller answer.
    by_contra hne
    have hlt : (maxSubsetSum T xs).ret < T := Nat.lt_of_le_of_ne hopt.1 hne
    exact hopt.2.2 T hlt le_rfl hreachable

/-! ## Running-time analysis -/

/-- The cost of solving an instance with `n` items and bound `T`. -/
def subsetSumCost (n T : Nat) : Nat :=
  (n + 1) * (T + 1)

/-- Constructing one fresh table row costs exactly `T + 1`. -/
lemma updateTable_time (x T : Nat) (table : Array Bool) :
    (updateTable x T table).time = T + 1 := by
  rfl

/-- Constructing all table rows costs exactly `xs.length * (T + 1)`. -/
lemma buildTable_time (T : Nat) (xs : List Nat) :
    (buildTable T xs).time = xs.length * (T + 1) := by
  -- Every list element contributes exactly one table update of cost `T + 1`.
  induction xs with
  | nil => simp [buildTable]
  | cons x xs ih =>
      simp [buildTable, updateTable_time, ih, Nat.succ_mul, Nat.add_comm]

/-- Scanning indices from `T` down costs at most `T + 1`. -/
lemma bestSum_time_le (T : Nat) (table : Array Bool) :
    (bestSum table T).time ≤ T + 1 := by
  -- Each recursive step checks one index and decreases the bound by one.
  induction T with
  | zero => simp [bestSum]
  | succ T ih =>
      by_cases h : table[T + 1]!
      · simp [bestSum, h]
      · simp only [bestSum, TimeM.time_of_bind, TimeM.time_of_tick, h]
        simp only [Bool.false_eq_true, if_false]
        omega

/-- Optimization subset sum satisfies the pseudo-polynomial cost bound. -/
theorem maxSubsetSum_time_le (T : Nat) (xs : List Nat) :
    (maxSubsetSum T xs).time ≤ subsetSumCost xs.length T := by
  -- Add the exact table-building cost to the upper bound for the final scan.
  calc
    (maxSubsetSum T xs).time =
        xs.length * (T + 1) + (bestSum (buildTable T xs).ret T).time := by
      simp [maxSubsetSum, buildTable_time]
    _ ≤ xs.length * (T + 1) + (T + 1) :=
      Nat.add_le_add_left (bestSum_time_le T _) _
    _ = subsetSumCost xs.length T := by
      simp [subsetSumCost, Nat.succ_mul]

/-- The derived decision procedure has the same recorded time as optimization. -/
lemma hasSubsetSum_time (T : Nat) (xs : List Nat) :
    (hasSubsetSum T xs).time = (maxSubsetSum T xs).time := by
  simp [hasSubsetSum]

/-- Decision subset sum satisfies the same pseudo-polynomial cost bound. -/
theorem hasSubsetSum_time_le (T : Nat) (xs : List Nat) :
    (hasSubsetSum T xs).time ≤ subsetSumCost xs.length T := by
  rw [hasSubsetSum_time]
  exact maxSubsetSum_time_le T xs

/-- For a fixed bound `T`, the cost is a function of the number of items. -/
def subsetSumCostN (T : Nat) (n : Nat) : Nat :=
  subsetSumCost n T

/-- For fixed `T`, subset sum has linear cost in the number of items. -/
theorem subsetSumCostN_bigO (T : Nat) :
    subsetSumCostN T =O fun n => n := by
  -- For `n ≥ 1`, use `n + 1 ≤ 2n`; the factor `T + 1` is constant.
  refine ⟨2 * (T + 1), 1, ?_⟩
  intro n hn
  have h : n + 1 ≤ 2 * n := by omega
  have hmul := Nat.mul_le_mul_right (T + 1) h
  simpa [subsetSumCostN, subsetSumCost, Nat.mul_assoc, Nat.mul_left_comm,
    Nat.mul_comm] using hmul

end SubsetSum
end Lean4CStheory.Algorithms.DynamicProgramming
