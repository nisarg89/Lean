import FairDivision.Finite.OrderedBundles
import FairDivision.Finite.SmallInstances

/-! Ordered allocations when the number of items is at most the number of agents. -/

set_option autoImplicit false

namespace FairDivision.Finite.SmallOrderedAllocation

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

end FairDivision.Finite.SmallOrderedAllocation
