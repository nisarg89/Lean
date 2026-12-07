import FairDivision.Finite.ExactFairness.ConsecutivePairing
import Mathlib.Data.List.Count
import Mathlib.Data.Finset.Basic

/-!
# Counting colors in a list of opposite-colored pairs

Every complete pair contributes exactly one vertex of each color.
-/

set_option autoImplicit false

namespace FairDivision

/-- Every opposite-colored pair contributes one selected vertex. -/
theorem flattenPairs_countP_mem {α : Type*} [DecidableEq α]
    (C : Finset α) (pairs : List (α × α))
    (hpair : ∀ q ∈ pairs, (q.1 ∈ C) ↔ (q.2 ∉ C)) :
    (flattenPairs pairs).countP (· ∈ C) = pairs.length := by
  induction pairs with
  | nil => simp [flattenPairs]
  | cons q qs ih =>
      have hq : (q.1 ∈ C) ↔ (q.2 ∉ C) := hpair q (by simp)
      have hqs : ∀ t ∈ qs, (t.1 ∈ C) ↔ (t.2 ∉ C) := by
        intro t ht
        exact hpair t (by simp [ht])
      have htail := ih hqs
      by_cases hleft : q.1 ∈ C
      · have hright : q.2 ∉ C := hq.mp hleft
        change List.countP (· ∈ C) ([q.1, q.2] ++ flattenPairs qs) =
          (q :: qs).length
        simp [hleft, hright, htail]
      · have hright : q.2 ∈ C := by
          by_contra hnot
          exact hleft (hq.mpr hnot)
        change List.countP (· ∈ C) ([q.1, q.2] ++ flattenPairs qs) =
          (q :: qs).length
        simp [hleft, hright, htail]

/-- Every opposite-colored pair contributes one unselected vertex. -/
theorem flattenPairs_countP_not_mem {α : Type*} [DecidableEq α]
    (C : Finset α) (pairs : List (α × α))
    (hpair : ∀ q ∈ pairs, (q.1 ∈ C) ↔ (q.2 ∉ C)) :
    (flattenPairs pairs).countP (· ∉ C) = pairs.length := by
  induction pairs with
  | nil => simp [flattenPairs]
  | cons q qs ih =>
      have hq : (q.1 ∈ C) ↔ (q.2 ∉ C) := hpair q (by simp)
      have hqs : ∀ t ∈ qs, (t.1 ∈ C) ↔ (t.2 ∉ C) := by
        intro t ht
        exact hpair t (by simp [ht])
      have htail := ih hqs
      have htail' : (flattenPairs qs).countP
          (fun x => !decide (x ∈ C)) = qs.length := by
        simpa only [decide_not] using htail
      by_cases hleft : q.1 ∈ C
      · have hright : q.2 ∉ C := hq.mp hleft
        change List.countP (· ∉ C) ([q.1, q.2] ++ flattenPairs qs) =
          (q :: qs).length
        simp [hleft, hright, htail']
      · have hright : q.2 ∈ C := by
          by_contra hnot
          exact hleft (hq.mpr hnot)
        change List.countP (· ∉ C) ([q.1, q.2] ++ flattenPairs qs) =
          (q :: qs).length
        simp [hleft, hright, htail']

end FairDivision
