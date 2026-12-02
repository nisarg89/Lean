import BalancedFairDivision.Addendum.TwoAgentRuntime
import BalancedFairDivision.Topology.PrimePower.PrimePowerHeterogeneousExistence
import FairDivision.Finite.SmallOrderedAllocation

/-! Base cases of the addendum's `thm:items-small`. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.SmallAgentBaseCases

/-- The encoded two-agent protocol supplies a balanced two-interval EF[1,1] allocation. -/
theorem two {m : ℕ} (v : TwoValuation m) :
    ∃ A : Allocation 2 m, IsBalanced A ∧ IsIntervalConnected 2 A ∧ IsEF11 v A := by
  obtain ⟨A, _, hBalanced, hConnected, hFair, _, _⟩ := twoAgent_encoded v
  exact ⟨A, hBalanced, hConnected, hFair⟩

export FairDivision.Finite.SmallOrderedAllocation (of_items_le_agents)

/-- For three agents and at most six items, balanced bundles have size at most two. -/
theorem three_connected_of_balanced {m : ℕ} (hm : m ≤ 6) {A : Allocation 3 m}
    (hBalanced : IsBalanced A) : IsIntervalConnected 2 A := by
  intro agent
  apply hasAtMostIntervals_of_card_le
  rcases hBalanced agent with hCard | hCard
  · rw [hCard]
    omega
  · rw [hCard]
    unfold upperSize
    split <;> omega

/-- The prime-power theorem plus balance closes the three-agent range through six items. -/
theorem three_of_items_le_six {m : ℕ} (hm : m ≤ 6)
    (v : Fin 3 → Finset (Fin m) → ℝ) :
    ∃ A : Allocation 3 m, IsBalanced A ∧ IsIntervalConnected 2 A ∧ IsEF11 v A := by
  obtain ⟨A, balanced, fair⟩ :=
    @heterogeneous_primePower_exists_balanced_ef11 3 1 m ⟨Nat.prime_three⟩ v
  exact ⟨A, balanced, three_connected_of_balanced hm balanced, fair⟩

/-- For four agents and at most eight items, balance alone gives two-interval bundles. -/
theorem four_connected_of_balanced {m : ℕ} (hm : m ≤ 8) {A : Allocation 4 m}
    (hBalanced : IsBalanced A) : IsIntervalConnected 2 A := by
  intro agent
  apply hasAtMostIntervals_of_card_le
  rcases hBalanced agent with hCard | hCard
  · rw [hCard]
    omega
  · rw [hCard]
    unfold upperSize
    split <;> omega

theorem four_of_items_le_eight {m : ℕ} (hm : m ≤ 8)
    (v : Fin 4 → Finset (Fin m) → ℝ) :
    ∃ A : Allocation 4 m, IsBalanced A ∧ IsIntervalConnected 2 A ∧ IsEF11 v A := by
  obtain ⟨A, balanced, fair⟩ := @heterogeneous_primePower_exists_balanced_ef11 2 2 m
    ⟨Nat.prime_two⟩ v
  exact ⟨A, balanced, four_connected_of_balanced hm balanced, fair⟩

end FairDivision.BF.Addendum.SmallAgentBaseCases
