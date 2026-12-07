import FairDivision.Finite.ExactFairness.CopySignPartition

/-!
# Counting an agent's copies from two allocations

The copies owned by one agent are the disjoint union of its `A`
items tagged false and its `B` items tagged true.
-/

set_option autoImplicit false

namespace FairDivision

noncomputable def assignmentFiber {n m : ℕ}
    (A : Fin m → Fin n) (i : Fin n) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun g => A g = i)

theorem mem_ownedItemCopies {n m : ℕ}
    (A B : Fin m → Fin n) (i : Fin n) (x : Fin m × Bool) :
    x ∈ ownedItemCopies A B i ↔ itemCopyOwner A B x = i := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

theorem ownedItemCopies_eq_union {n m : ℕ}
    (A B : Fin m → Fin n) (i : Fin n) :
    ownedItemCopies A B i =
      (assignmentFiber A i).product {false} ∪
        (assignmentFiber B i).product {true} := by
  classical
  ext x
  cases x with
  | mk g s =>
      cases s <;>
        simp [mem_ownedItemCopies, assignmentFiber, itemCopyOwner]


theorem ownedItemCopies_card {n m : ℕ}
    (A B : Fin m → Fin n) (i : Fin n) :
    (ownedItemCopies A B i).card =
      (assignmentFiber A i).card + (assignmentFiber B i).card := by
  classical
  rw [ownedItemCopies_eq_union]
  have hdisj : Disjoint
      ((assignmentFiber A i).product {false})
      ((assignmentFiber B i).product {true}) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hsfalse : x.2 = false :=
      Finset.mem_singleton.mp (Finset.mem_product.mp hx).2
    have hstrue : x.2 = true :=
      Finset.mem_singleton.mp (Finset.mem_product.mp hy).2
    have hfalse : false = true := hsfalse.symm.trans hstrue
    cases hfalse
  rw [Finset.card_union_of_disjoint hdisj]
  simp

end FairDivision
