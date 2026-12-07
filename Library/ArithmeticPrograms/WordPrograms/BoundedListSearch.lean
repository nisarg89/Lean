import Mathlib.Data.List.Defs

/-!
# A counted finite scan

Mathlib's `List.chooseX` returns the first element satisfying a decidable
predicate, but does not expose a count of predicate tests. This small
reusable scan carries that count and proves the elementary length bound.
The count is for predicate invocations, not bit operations inside a test.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Scan a list from left to right until a Boolean predicate succeeds.
The first component counts predicate evaluations. -/
def boundedFirst {α : Type*} (p : α → Bool) :
    List α → Nat × Option α
  | [] => (0, none)
  | a :: xs =>
      if p a then (1, some a)
      else
        let r := boundedFirst p xs
        (r.1 + 1, r.2)

/-- The scan tests at most the length of its input list. -/
theorem boundedFirst_tests_le_length {α : Type*} (p : α → Bool) :
    ∀ xs : List α, (boundedFirst p xs).1 ≤ xs.length := by
  intro xs
  induction xs with
  | nil => simp [boundedFirst]
  | cons a xs ih =>
      cases hp : p a with
      | false =>
          simpa [boundedFirst, hp, Nat.succ_eq_add_one] using
            (Nat.add_le_add_right ih 1)
      | true => simp [boundedFirst, hp]

/-- If some listed candidate succeeds, the counted scan returns a listed
candidate satisfying the predicate. -/
theorem boundedFirst_success_of_exists {α : Type*} (p : α → Bool) :
    ∀ xs : List α,
      (∃ a, a ∈ xs ∧ p a = true) →
      ∃ a, (boundedFirst p xs).2 = some a ∧ a ∈ xs ∧ p a = true := by
  intro xs
  induction xs with
  | nil =>
      intro h
      obtain ⟨a, ha, _⟩ := h
      cases ha
  | cons x xs ih =>
      intro h
      cases hp : p x with
      | true =>
          exact ⟨x, by simp [boundedFirst, hp], by simp, hp⟩
      | false =>
          have htail : ∃ a, a ∈ xs ∧ p a = true := by
            obtain ⟨a, ha, hpa⟩ := h
            rcases List.mem_cons.mp ha with rfl | ha
            · simp [hp] at hpa
            · exact ⟨a, ha, hpa⟩
          obtain ⟨a, hfound, ha, hpa⟩ := ih htail
          exact ⟨a, by simp [boundedFirst, hp, hfound],
            List.mem_cons_of_mem x ha, hpa⟩

/-- If the scan returns a candidate, its count is positive. -/
theorem boundedFirst_tests_pos_of_success {α : Type*} (p : α → Bool) :
    ∀ (xs : List α) (a : α),
      (boundedFirst p xs).2 = some a → 0 < (boundedFirst p xs).1 := by
  intro xs
  induction xs with
  | nil => simp [boundedFirst]
  | cons x xs ih =>
      intro a h
      cases hp : p x with
      | true => simp [boundedFirst, hp]
      | false =>
          simp only [boundedFirst, hp, Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact Nat.zero_lt_succ _


/-- Short-circuit conjunction with a count of Boolean predicate evaluations. -/
def boundedAll {α : Type*} (p : α → Bool) :
    List α → Nat × Bool
  | [] => (0, true)
  | a :: xs =>
      if p a then
        let r := boundedAll p xs
        (r.1 + 1, r.2)
      else (1, false)

/-- Short-circuit conjunction tests at most every listed element once. -/
theorem boundedAll_tests_le_length {α : Type*} (p : α → Bool) :
    ∀ xs : List α, (boundedAll p xs).1 ≤ xs.length := by
  intro xs
  induction xs with
  | nil => simp [boundedAll]
  | cons a xs ih =>
      cases hp : p a with
      | false => simp [boundedAll, hp]
      | true =>
          simpa [boundedAll, hp, Nat.succ_eq_add_one] using
            (Nat.add_le_add_right ih 1)

/-- The counted conjunction has the same Boolean result as `List.all`. -/
theorem boundedAll_result_eq_all {α : Type*} (p : α → Bool) :
    ∀ xs : List α, (boundedAll p xs).2 = xs.all p := by
  intro xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      cases hp : p a with
      | false => simp [boundedAll, hp]
      | true => simp [boundedAll, hp, ih]

end FairDivision.FE
