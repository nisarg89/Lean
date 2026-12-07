import FairDivision.Finite.ExactFairness.GlobalPairCount

/-!
# Pairing the last agent remainders globally

After each agent pairs its own item copies, the remaining list has
even length. Consecutive pairing therefore exhausts it without a
final leftover.
-/

set_option autoImplicit false

namespace FairDivision

noncomputable def allAgentRemainders {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) :
    List (CopyVertex m) :=
  (Finset.univ : Finset (Fin n)).toList.flatMap
    (fun i => (agentPriceRemainder A B p i).toList)

theorem allAgentRemainders_length {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) :
    (allAgentRemainders A B p).length =
      ∑ i : Fin n, (agentPriceRemainder A B p i).toList.length := by
  simp [allAgentRemainders, List.length_flatMap]

theorem allAgentRemainders_even {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) :
    (allAgentRemainders A B p).length % 2 = 0 := by
  rw [allAgentRemainders_length]
  exact global_agent_remainders_even A B p

/-- All final remainders can be paired, with none left over. -/
theorem globalRemainderPairing_complete {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) :
    (consecutivePairing (allAgentRemainders A B p)).2 = none := by
  have hcount := consecutivePairing_length (allAgentRemainders A B p)
  have heven := allAgentRemainders_even A B p
  cases h : (consecutivePairing (allAgentRemainders A B p)).2 with
  | none => rfl
  | some x =>
      simp [h] at hcount
      omega

end FairDivision
