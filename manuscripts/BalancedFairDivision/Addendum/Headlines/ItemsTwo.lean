import BalancedFairDivision.Addendum.HeterogeneousTwoRestrictedWitnesses

/-! Contract: `thm:items-two`. For every prime-power n, every ordered set of m
items, and arbitrary valuations v_i : 2^M → ℝ, there is a balanced 2-connected
EF[2,2] allocation. -/

set_option autoImplicit false

namespace FairDivision.BF.Headlines

open FairDivision FairDivision.BF.Addendum
open HeterogeneousTwoRestrictedWitnesses

theorem items_two (n m : ℕ) (hn : IsPrimePowerAgentCount n)
    (v : Fin n → Finset (Fin m) → ℝ) :
    ∃ A : Allocation n m, IsBalanced A ∧ IsIntervalConnected 2 A ∧
      IsEFkk 2 v A := by
  obtain ⟨A, balanced, connected, fair⟩ := two_deletion_restricted_witnesses hn v
  exact ⟨A, balanced, connected, fair.isEFkk⟩

end FairDivision.BF.Headlines
