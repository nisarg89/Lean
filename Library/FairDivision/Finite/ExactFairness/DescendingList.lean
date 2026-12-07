import Mathlib.Data.List.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic

/-!
# A finite list sorted by an arbitrary real score

Stable insertion sort permits ties in the score, so no artificial
linear order on real-valued prices or item-copy vertices is needed.
The resulting list enumerates a finset exactly once and is pairwise
nonincreasing in the score.
-/

set_option autoImplicit false

namespace FairDivision

/-- Enumerate a finite set in nonincreasing order of a real score. -/
noncomputable def descendingList {α : Type*} [DecidableEq α]
    (u : α → ℝ) (S : Finset α) : List α := by
  classical
  exact S.toList.insertionSort (fun x y => u x ≥ u y)

theorem mem_descendingList {α : Type*} [DecidableEq α]
    (u : α → ℝ) (S : Finset α) (x : α) :
    x ∈ descendingList u S ↔ x ∈ S := by
  classical
  simp [descendingList]

theorem descendingList_length {α : Type*} [DecidableEq α]
    (u : α → ℝ) (S : Finset α) :
    (descendingList u S).length = S.card := by
  classical
  simp [descendingList, Finset.length_toList]

theorem descendingList_nodup {α : Type*} [DecidableEq α]
    (u : α → ℝ) (S : Finset α) :
    (descendingList u S).Nodup := by
  classical
  unfold descendingList
  exact (List.perm_insertionSort (fun x y => u x ≥ u y) S.toList).nodup_iff.mpr
    S.nodup_toList

theorem descendingList_pairwise {α : Type*} [DecidableEq α]
    (u : α → ℝ) (S : Finset α) :
    (descendingList u S).Pairwise (fun x y => u x ≥ u y) := by
  classical
  let r : α → α → Prop := fun x y => u x ≥ u y
  letI : Std.Total r := ⟨fun x y => le_total (u y) (u x)⟩
  letI : IsTrans α r := ⟨by
    intro x y z hxy hyz
    change u y ≤ u x at hxy
    change u z ≤ u y at hyz
    change u z ≤ u x
    exact le_trans hyz hxy⟩
  exact List.pairwise_insertionSort r S.toList

end FairDivision
