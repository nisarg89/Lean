import BalancedFairDivision.Addendum.ItemsThreeWitnessFeasibility

/-! `thm:items-three`. For every prime-power n, every ordered set of m
items, and arbitrary valuations v_i : 2^M → ℝ, there is a balanced 3-connected
EF[1,1] allocation. -/

set_option autoImplicit false

namespace FairDivision.BF.Headlines

open FairDivision FairDivision.BF.Addendum

theorem items_three (n m : ℕ) (hn : IsPrimePowerAgentCount n)
    (v : Fin n → Finset (Fin m) → ℝ) :
    ∃ A : Allocation n m, IsBalanced A ∧ IsIntervalConnected 3 A ∧
      IsEF11 v A := by
  obtain ⟨A, _, balanced, connected, fair⟩ := queryUpper_heterogeneous_three v
    (ItemsThreeWitnessFeasibility.three_interval_restricted_witnesses hn v)
  exact ⟨A, balanced, connected, fair⟩


end FairDivision.BF.Headlines
