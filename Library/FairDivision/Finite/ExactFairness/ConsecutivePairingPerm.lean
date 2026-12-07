import FairDivision.Finite.ExactFairness.ConsecutivePairing
import Mathlib.Data.List.Perm.Basic

/-!
# Permutation invariants for separately paired lists

Pairing three lists separately and moving their optional remainders to
the end preserves the multiset of entries. This is the bookkeeping
step used by each agent's price-sign lists.
-/

set_option autoImplicit false

namespace FairDivision

/-- Moving the three optional remainders after all complete pairs does
not change the multiset of list entries. -/
theorem flattened_three_pairings_perm {α : Type*} [DecidableEq α]
    (xs ys zs : List α) :
    (flattenPairs (consecutivePairing xs).1 ++
      flattenPairs (consecutivePairing ys).1 ++
      flattenPairs (consecutivePairing zs).1 ++
      (consecutivePairing xs).2.toList ++
      (consecutivePairing ys).2.toList ++
      (consecutivePairing zs).2.toList).Perm (xs ++ ys ++ zs) := by
  classical
  apply List.perm_iff_count.mpr
  intro x
  have hx := congrArg (List.count x) (flatten_consecutivePairing xs)
  have hy := congrArg (List.count x) (flatten_consecutivePairing ys)
  have hz := congrArg (List.count x) (flatten_consecutivePairing zs)
  simp only [List.count_append] at hx hy hz ⊢
  omega

end FairDivision
