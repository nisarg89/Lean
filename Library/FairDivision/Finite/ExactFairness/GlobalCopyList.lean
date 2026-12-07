import FairDivision.Finite.ExactFairness.AgentCopyList
import FairDivision.Finite.ExactFairness.OwnedCopyCard

/-!
# All item copies occur once across the agent lists

Every item copy has a unique owner in the superimposed allocations.
Concatenating the owners' ordered sign lists therefore enumerates the
entire two-copy vertex type without repetition.
-/

set_option autoImplicit false

namespace FairDivision

noncomputable def allAgentCopyLists {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) :
    List (Fin m × Bool) :=
  (Finset.univ : Finset (Fin n)).toList.flatMap
    (fun i => agentCopyList A B p i)

theorem allAgentCopyLists_nodup {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) :
    (allAgentCopyLists A B p).Nodup := by
  classical
  unfold allAgentCopyLists
  apply List.nodup_flatMap.mpr
  constructor
  · intro i _
    exact agentCopyList_nodup A B p i
  · apply (Finset.univ : Finset (Fin n)).nodup_toList.imp
    intro i j hij
    apply List.disjoint_iff_ne.mpr
    intro x hx y hy hxy
    subst y
    have hi : itemCopyOwner A B x = i :=
      (mem_ownedItemCopies A B i x).mp
        ((mem_agentCopyList A B p i x).mp hx)
    have hj : itemCopyOwner A B x = j :=
      (mem_ownedItemCopies A B j x).mp
        ((mem_agentCopyList A B p j x).mp hy)
    exact hij (hi.symm.trans hj)

theorem mem_allAgentCopyLists {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ)
    (x : Fin m × Bool) : x ∈ allAgentCopyLists A B p := by
  classical
  unfold allAgentCopyLists
  apply List.mem_flatMap.mpr
  refine ⟨itemCopyOwner A B x, ?_, ?_⟩
  · simp
  · exact (mem_agentCopyList A B p _ x).mpr
      ((mem_ownedItemCopies A B _ x).mpr rfl)

/-- The global ordered lists are a permutation of all item copies. -/
theorem allAgentCopyLists_perm_univ {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) :
    (allAgentCopyLists A B p).Perm
      (Finset.univ : Finset (Fin m × Bool)).toList := by
  classical
  apply List.perm_iff_count.mpr
  intro x
  have hleft := (List.nodup_iff_count_eq_one.mp
    (allAgentCopyLists_nodup A B p)) x
      (mem_allAgentCopyLists A B p x)
  have hright := (List.nodup_iff_count_eq_one.mp
    (Finset.univ : Finset (Fin m × Bool)).nodup_toList) x
      (by simp)
  exact hleft.trans hright.symm

end FairDivision
