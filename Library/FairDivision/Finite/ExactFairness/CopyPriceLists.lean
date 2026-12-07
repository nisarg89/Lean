import FairDivision.Finite.ExactFairness.DescendingList
import FairDivision.Finite.ExactFairness.ConsecutivePairing
import Mathlib.Data.Fintype.Prod

/-!
# Item-copy lists for the price recoloring

Each item has an `A` copy and a `B` copy. For each agent, positive-price
copies are ordered by decreasing price, negative-price copies by
decreasing magnitude, and zero-price copies are collected separately.
These are the three lists paired consecutively in the manuscript.
-/

set_option autoImplicit false

namespace FairDivision

/-- The agent owning one of an item's two copies. -/
def itemCopyOwner {n m : ℕ}
    (A B : Fin m → Fin n) (x : Fin m × Bool) : Fin n :=
  if x.2 then B x.1 else A x.1

/-- The price carried by either copy of an item. -/
def itemCopyPrice {m : ℕ} (p : Fin m → ℝ)
    (x : Fin m × Bool) : ℝ := p x.1

/-- Copies of positive-priced items owned by one agent. -/
noncomputable def positiveItemCopies {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ)
    (i : Fin n) : Finset (Fin m × Bool) := by
  classical
  exact Finset.univ.filter
    (fun x => itemCopyOwner A B x = i ∧ 0 < itemCopyPrice p x)

/-- Copies of negative-priced items owned by one agent. -/
noncomputable def negativeItemCopies {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ)
    (i : Fin n) : Finset (Fin m × Bool) := by
  classical
  exact Finset.univ.filter
    (fun x => itemCopyOwner A B x = i ∧ itemCopyPrice p x < 0)

/-- Copies of zero-priced items owned by one agent. -/
noncomputable def zeroItemCopies {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ)
    (i : Fin n) : Finset (Fin m × Bool) := by
  classical
  exact Finset.univ.filter
    (fun x => itemCopyOwner A B x = i ∧ itemCopyPrice p x = 0)

/-- The positive-price list in decreasing price order. -/
noncomputable def positiveCopyList {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ)
    (i : Fin n) : List (Fin m × Bool) :=
  descendingList (itemCopyPrice p) (positiveItemCopies A B p i)

/-- The negative-price list in decreasing magnitude order. -/
noncomputable def negativeCopyList {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ)
    (i : Fin n) : List (Fin m × Bool) :=
  descendingList (fun x => -itemCopyPrice p x)
    (negativeItemCopies A B p i)

/-- Zero-price copies need no price ordering. -/
noncomputable def zeroCopyList {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ)
    (i : Fin n) : List (Fin m × Bool) :=
  (zeroItemCopies A B p i).toList

theorem positiveCopyList_pairwise {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) (i : Fin n) :
    (positiveCopyList A B p i).Pairwise
      (fun x y => itemCopyPrice p x ≥ itemCopyPrice p y) :=
  descendingList_pairwise (itemCopyPrice p) (positiveItemCopies A B p i)

theorem negativeCopyList_pairwise {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) (i : Fin n) :
    (negativeCopyList A B p i).Pairwise
      (fun x y => -itemCopyPrice p x ≥ -itemCopyPrice p y) :=
  descendingList_pairwise (fun x => -itemCopyPrice p x)
    (negativeItemCopies A B p i)

/-- Pair consecutive entries in each sign list. -/
noncomputable def signPairings {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) (i : Fin n) :
    (List ((Fin m × Bool) × (Fin m × Bool)) × Option (Fin m × Bool)) ×
    (List ((Fin m × Bool) × (Fin m × Bool)) × Option (Fin m × Bool)) ×
    (List ((Fin m × Bool) × (Fin m × Bool)) × Option (Fin m × Bool)) :=
  (consecutivePairing (positiveCopyList A B p i),
   consecutivePairing (negativeCopyList A B p i),
   consecutivePairing (zeroCopyList A B p i))

end FairDivision
