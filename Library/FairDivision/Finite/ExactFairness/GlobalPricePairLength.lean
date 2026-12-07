import FairDivision.Finite.ExactFairness.GlobalRemainderPairing

/-!
# Exactly one pair class per original item

All within-agent price pairs plus the globally paired remainders form
exactly `m` pairs from the `2m` item copies.
-/

set_option autoImplicit false

namespace FairDivision

noncomputable def allAgentPricePairs {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) :
    List (CopyPair m) :=
  (Finset.univ : Finset (Fin n)).toList.flatMap
    (fun i => agentPricePairs A B p i)

noncomputable def allPricePairs {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) :
    List (CopyPair m) :=
  allAgentPricePairs A B p ++
    (consecutivePairing (allAgentRemainders A B p)).1

theorem allAgentPricePairs_length {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) :
    (allAgentPricePairs A B p).length =
      ∑ i : Fin n, (agentPricePairs A B p i).length := by
  simp [allAgentPricePairs, List.length_flatMap]

/-- The ordered construction yields precisely `m` two-copy pairs. -/
theorem allPricePairs_length {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) :
    (allPricePairs A B p).length = m := by
  have hglobal := global_agent_pair_count A B p
  have hremcount := consecutivePairing_length
    (allAgentRemainders A B p)
  rw [globalRemainderPairing_complete A B p] at hremcount
  simp only [Option.toList_none, List.length_nil, add_zero] at hremcount
  rw [allAgentRemainders_length] at hremcount
  simp only [allPricePairs, List.length_append,
    allAgentPricePairs_length]
  omega

end FairDivision
