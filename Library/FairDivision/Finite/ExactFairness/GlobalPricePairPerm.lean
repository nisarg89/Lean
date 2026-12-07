import FairDivision.Finite.ExactFairness.GlobalPricePairLength
import FairDivision.Finite.ExactFairness.GlobalCopyList

/-!
# The global price pairs cover all item copies

Within-agent pairs plus globally paired remainders are merely a
reordering of the original two copies of each item. This provides
the complete second pair partition for the Birkhoff two-coloring.
-/

set_option autoImplicit false

namespace FairDivision

/-- Flattening the `m` constructed pairs lists every item copy exactly
once, in some order. -/
theorem allPricePairs_perm_univ {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) :
    (flattenPairs (allPricePairs A B p)).Perm
      (Finset.univ : Finset (CopyVertex m)).toList := by
  classical
  let is : List (Fin n) := (Finset.univ : Finset (Fin n)).toList
  let f : Fin n → List (CopyVertex m) :=
    fun i => flattenPairs (agentPricePairs A B p i)
  let g : Fin n → List (CopyVertex m) :=
    fun i => (agentPriceRemainder A B p i).toList
  have hflatAgent : flattenPairs (allAgentPricePairs A B p) =
      is.flatMap f := by
    simp [is, f, allAgentPricePairs, flattenPairs, List.flatMap_assoc]
  have hflatRem : flattenPairs
      (consecutivePairing (allAgentRemainders A B p)).1 =
        allAgentRemainders A B p := by
    have h := flatten_consecutivePairing (allAgentRemainders A B p)
    rw [globalRemainderPairing_complete A B p] at h
    simpa using h
  have hstart : flattenPairs (allPricePairs A B p) =
      is.flatMap f ++ is.flatMap g := by
    calc
      flattenPairs (allPricePairs A B p) =
          flattenPairs (allAgentPricePairs A B p) ++
            flattenPairs
              (consecutivePairing (allAgentRemainders A B p)).1 := by
        simp [allPricePairs, flattenPairs, List.flatMap_append]
      _ = is.flatMap f ++ is.flatMap g := by
        rw [hflatAgent, hflatRem]
        rfl
  have hshuffle : (is.flatMap f ++ is.flatMap g).Perm
      (is.flatMap (fun i => f i ++ g i)) :=
    List.flatMap_append_perm is f g
  have hlocal : (is.flatMap (fun i => f i ++ g i)).Perm
      (allAgentCopyLists A B p) := by
    change (is.flatMap (fun i => f i ++ g i)).Perm
      (is.flatMap (fun i => agentCopyList A B p i))
    exact List.Perm.flatMap_left is (fun i _ =>
      agentPricePairs_perm_agentCopyList A B p i)
  rw [hstart]
  exact (hshuffle.trans hlocal).trans
    (allAgentCopyLists_perm_univ A B p)

/-- No vertex appears twice among the global pairs. -/
theorem allPricePairs_nodup {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) :
    (flattenPairs (allPricePairs A B p)).Nodup :=
  (allPricePairs_perm_univ A B p).nodup_iff.mpr
    (Finset.univ : Finset (CopyVertex m)).nodup_toList

end FairDivision
