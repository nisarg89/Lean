import FairDivision.Finite.ExactFairness.AgentCopyPairing
import FairDivision.Finite.ExactFairness.AgentCopyList
import FairDivision.Finite.ExactFairness.ConsecutivePairingPerm

/-!
# Agent pairing covers its copies exactly once

After complete sign-list pairs and a final pairing of their remainders,
all paired endpoints plus the one optional leftover are a permutation
of the agent's original copy list. Hence no copy is lost or repeated.
-/

set_option autoImplicit false

namespace FairDivision

theorem agentPricePairs_perm_agentCopyList {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) (i : Fin n) :
    (flattenPairs (agentPricePairs A B p i) ++
      (agentPriceRemainder A B p i).toList).Perm
        (agentCopyList A B p i) := by
  classical
  have hthree := flattened_three_pairings_perm
    (positiveCopyList A B p i)
    (negativeCopyList A B p i)
    (zeroCopyList A B p i)
  rw [flatten_agentPricePairs]
  simpa [positivePricePairing, negativePricePairing,
    zeroPricePairing, agentSignRemainders, agentCopyList,
    List.append_assoc] using hthree


theorem agentPricePairs_nodup {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) (i : Fin n) :
    (flattenPairs (agentPricePairs A B p i) ++
      (agentPriceRemainder A B p i).toList).Nodup := by
  exact (agentPricePairs_perm_agentCopyList A B p i).nodup_iff.mpr
    (agentCopyList_nodup A B p i)

theorem mem_agentPricePairs_or_remainder {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) (i : Fin n)
    (x : CopyVertex m) :
    x ∈ flattenPairs (agentPricePairs A B p i) ++
      (agentPriceRemainder A B p i).toList ↔
      x ∈ ownedItemCopies A B i := by
  rw [(agentPricePairs_perm_agentCopyList A B p i).mem_iff]
  exact mem_agentCopyList A B p i x

end FairDivision
