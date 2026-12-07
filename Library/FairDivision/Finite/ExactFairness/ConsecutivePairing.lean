import Mathlib.Data.List.Induction

/-!
# Pairing consecutive entries of a finite list

The price-recoloring proof pairs adjacent entries in each sorted sign
list. This elementary list operation records all complete pairs and,
when the list has odd length, its one remaining entry.
-/

set_option autoImplicit false

namespace FairDivision

/-- Pair successive list entries, leaving at most the final entry. -/
def consecutivePairing {α : Type*} : List α → List (α × α) × Option α
  | [] => ([], none)
  | [x] => ([], some x)
  | x :: y :: rest =>
      let tail := consecutivePairing rest
      ((x, y) :: tail.1, tail.2)

/-- Forget the pair boundaries in a list of ordered pairs. -/
def flattenPairs {α : Type*} (pairs : List (α × α)) : List α :=
  pairs.flatMap (fun q => [q.1, q.2])

/-- Consecutive pairing preserves the original list, with the optional
unpaired entry at the end. -/
theorem flatten_consecutivePairing {α : Type*} (xs : List α) :
    flattenPairs (consecutivePairing xs).1 ++
      (consecutivePairing xs).2.toList = xs := by
  induction xs using List.twoStepInduction with
  | nil => rfl
  | singleton x => rfl
  | cons_cons x y rest ih =>
      simpa [consecutivePairing, flattenPairs] using ih

/-- The number of paired entries plus the optional remainder is the
length of the original list. -/
theorem consecutivePairing_length {α : Type*} (xs : List α) :
    2 * (consecutivePairing xs).1.length +
      (consecutivePairing xs).2.toList.length = xs.length := by
  induction xs using List.twoStepInduction with
  | nil => rfl
  | singleton x => rfl
  | cons_cons x y rest ih =>
      simp only [consecutivePairing, List.length_cons]
      omega

/-- Every pair contributes exactly two flattened entries. -/
theorem flattenPairs_length {α : Type*} (pairs : List (α × α)) :
    (flattenPairs pairs).length = 2 * pairs.length := by
  induction pairs with
  | nil => rfl
  | cons q rest ih =>
      have hstep : (flattenPairs (q :: rest)).length =
          2 + (flattenPairs rest).length := by
            simp [flattenPairs]
            omega
      rw [hstep, ih]
      simp
      omega

end FairDivision
