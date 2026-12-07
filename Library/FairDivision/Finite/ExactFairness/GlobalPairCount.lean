import FairDivision.Finite.ExactFairness.AgentPairCard
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Even number of agent pairing remainders

Across all agents, two copies of every item occur. Each completed
agent pair consumes two copies. Therefore the number of one-copy
remainders is even and they can be paired globally.
-/

set_option autoImplicit false

namespace FairDivision

theorem sum_assignmentFiber_card {n m : ℕ}
    (A : Fin m → Fin n) :
    (∑ i : Fin n, (assignmentFiber A i).card) = m := by
  classical
  have hmaps : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).MapsTo
      A (Finset.univ : Finset (Fin n)) := by
    intro g _
    exact Finset.mem_univ _
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin m)))
    (t := (Finset.univ : Finset (Fin n)))
    (f := A) hmaps
  simpa [assignmentFiber] using h.symm

/-- Total agent pairs and remaining copies account for exactly two
copies of each item. -/
theorem global_agent_pair_count {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) :
    2 * (∑ i : Fin n, (agentPricePairs A B p i).length) +
      (∑ i : Fin n, (agentPriceRemainder A B p i).toList.length) =
        2 * m := by
  have hsum :
      (∑ i : Fin n, (2 * (agentPricePairs A B p i).length +
        (agentPriceRemainder A B p i).toList.length)) =
      ∑ i : Fin n, ((assignmentFiber A i).card +
        (assignmentFiber B i).card) := by
    apply Finset.sum_congr rfl
    intro i _
    exact agentPricePairs_card A B p i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [sum_assignmentFiber_card A, sum_assignmentFiber_card B] at hsum
  omega

/-- The number of globally unpaired item copies is even. -/
theorem global_agent_remainders_even {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) :
    (∑ i : Fin n,
      (agentPriceRemainder A B p i).toList.length) % 2 = 0 := by
  have hcount := global_agent_pair_count A B p
  omega

end FairDivision
