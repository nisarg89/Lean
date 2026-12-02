import BalancedFairDivision.Addendum.TwoAgentRuntime
import BalancedFairDivision.PrimePowerHeterogeneousExistence
import FairDivision.Finite.SmallInstances

/-! Base cases of the addendum's `thm:items-small`. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.SmallAgentBaseCases

/-- The encoded two-agent protocol supplies a balanced two-interval EF[1,1] allocation. -/
theorem two {m : ℕ} (v : TwoValuation m) :
    ∃ A : Allocation 2 m, IsBalanced A ∧ IsIntervalConnected 2 A ∧ IsEF11 v A := by
  obtain ⟨A, _, hBalanced, hConnected, hFair, _, _⟩ := twoAgent_encoded v
  exact ⟨A, hBalanced, hConnected, hFair⟩

/-- When there are at most as many items as agents, singleton and empty bundles suffice. -/
theorem of_items_le_agents {n m : ℕ} (hn : 0 < n) (hm : m ≤ n)
    (v : Fin n → Finset (Fin m) → ℝ) :
    ∃ A : Allocation n m, IsBalanced A ∧ IsIntervalConnected 2 A ∧ IsEF11 v A := by
  let A : Allocation n m := injectiveAllocation hm
  have hInjective : Function.Injective A := by
    intro first second hEq
    exact Fin.ext (congrArg (fun agent : Fin n => agent.val) hEq)
  have hCard := bundle_card_le_one_of_injective A hInjective
  exact ⟨A, injectiveAllocation_balanced hn hm,
    fun agent => hasAtMostIntervals_of_card_le ((hCard agent).trans (by decide)),
    ef11_of_bundle_card_le_one v A hCard⟩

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
