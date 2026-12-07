import FairDivision.Finite.ExactFairness.CopySignPartition
import Mathlib.Data.List.Nodup

/-!
# An agent's complete ordered item-copy list

The three sign lists enumerate exactly the copies owned by one agent,
without repeats. Their order puts positive prices first, then negative
magnitudes, then zero prices; each sign group retains its own sorting.
-/

set_option autoImplicit false

namespace FairDivision

noncomputable def agentCopyList {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) (i : Fin n) :
    List (Fin m × Bool) :=
  positiveCopyList A B p i ++ negativeCopyList A B p i ++
    zeroCopyList A B p i

theorem mem_agentCopyList {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) (i : Fin n)
    (x : Fin m × Bool) :
    x ∈ agentCopyList A B p i ↔ x ∈ ownedItemCopies A B i := by
  classical
  have hsign := congrArg (fun S : Finset (Fin m × Bool) => x ∈ S)
    (sign_copies_partition A B p i)
  simpa [agentCopyList, positiveCopyList, negativeCopyList,
    zeroCopyList, Finset.mem_union, mem_descendingList,
    List.mem_append] using hsign

theorem agentCopyList_nodup {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) (i : Fin n) :
    (agentCopyList A B p i).Nodup := by
  classical
  have hP := descendingList_nodup (itemCopyPrice p)
    (positiveItemCopies A B p i)
  have hN := descendingList_nodup (fun x => -itemCopyPrice p x)
    (negativeItemCopies A B p i)
  have hZ := (zeroItemCopies A B p i).nodup_toList
  have hPN : List.Disjoint
      (positiveCopyList A B p i) (negativeCopyList A B p i) := by
    apply List.disjoint_iff_ne.mpr
    intro x hx y hy heq
    subst y
    exact (Finset.disjoint_left.mp
      (positive_negative_disjoint A B p i))
      ((mem_descendingList _ _ _).mp hx)
      ((mem_descendingList _ _ _).mp hy)
  have hPZ : List.Disjoint
      (positiveCopyList A B p i) (zeroCopyList A B p i) := by
    apply List.disjoint_iff_ne.mpr
    intro x hx y hy heq
    subst y
    exact (Finset.disjoint_left.mp
      (positive_zero_disjoint A B p i))
      ((mem_descendingList _ _ _).mp hx)
      (by simpa [zeroCopyList] using hy)
  have hNZ : List.Disjoint
      (negativeCopyList A B p i) (zeroCopyList A B p i) := by
    apply List.disjoint_iff_ne.mpr
    intro x hx y hy heq
    subst y
    exact (Finset.disjoint_left.mp
      (negative_zero_disjoint A B p i))
      ((mem_descendingList _ _ _).mp hx)
      (by simpa [zeroCopyList] using hy)
  have hPNZ : List.Disjoint
      (positiveCopyList A B p i ++ negativeCopyList A B p i)
      (zeroCopyList A B p i) := by
    apply List.disjoint_iff_ne.mpr
    intro x hx y hy heq
    have hx' := List.mem_append.mp hx
    rcases hx' with hxP | hxN
    · exact (List.disjoint_iff_ne.mp hPZ) x hxP y hy heq
    · exact (List.disjoint_iff_ne.mp hNZ) x hxN y hy heq
  exact (hP.append hN hPN).append hZ hPNZ

end FairDivision
