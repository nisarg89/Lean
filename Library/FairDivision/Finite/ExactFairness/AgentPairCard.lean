import FairDivision.Finite.ExactFairness.AgentPairPerm
import FairDivision.Finite.ExactFairness.OwnedCopyCard

/-!
# Counting price-ordered pairs for one agent

Each completed pair contributes two owned copies. The agent has at
most one remaining copy, and the total count equals the sizes of its
two original bundles.
-/

set_option autoImplicit false

namespace FairDivision

theorem agentCopyList_length {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) (i : Fin n) :
    (agentCopyList A B p i).length =
      (ownedItemCopies A B i).card := by
  classical
  have hset : (agentCopyList A B p i).toFinset =
      ownedItemCopies A B i := by
    ext x
    simpa using mem_agentCopyList A B p i x
  calc
    (agentCopyList A B p i).length =
        (agentCopyList A B p i).toFinset.card := by
          exact (List.toFinset_card_of_nodup
            (agentCopyList_nodup A B p i)).symm
    _ = (ownedItemCopies A B i).card := congrArg Finset.card hset

/-- The pair count and optional remainder exactly account for both
original bundles of this agent. -/
theorem agentPricePairs_card {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) (i : Fin n) :
    2 * (agentPricePairs A B p i).length +
      (agentPriceRemainder A B p i).toList.length =
      (assignmentFiber A i).card + (assignmentFiber B i).card := by
  have hperm := (agentPricePairs_perm_agentCopyList A B p i).length_eq
  simp only [List.length_append, flattenPairs_length] at hperm
  rw [agentCopyList_length, ownedItemCopies_card] at hperm
  exact hperm

end FairDivision
