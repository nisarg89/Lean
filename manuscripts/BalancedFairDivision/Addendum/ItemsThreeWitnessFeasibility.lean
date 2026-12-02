import BalancedFairDivision.Addendum.ItemsThreeDisjointPoolCarriers
import BalancedFairDivision.Addendum.ItemsThreeRestrictedWitnesses

/-! Balanced three-interval EF[1,1] with witnesses in the fixed query family. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ItemsThreeWitnessFeasibility

open ItemsThreeDisjointPoolCarriers ItemsThreeRestrictedWitnesses

theorem three_interval_restricted_witnesses {n m : ℕ} (hn : IsPrimePowerAgentCount n)
    (v : Fin n → Finset (Fin m) → ℝ) : RestrictedWitnessFeasible 3 1 v := by
  have atLeastTwo : 2 ≤ n := by
    obtain ⟨p, exponent, prime, positive, rfl⟩ := hn
    exact Nat.one_lt_pow (by omega) prime.one_lt
  rcases le_or_gt m n with fewItems | manyItems
  · exact restrictedWitnessFeasible_of_items_le_agents (by omega) fewItems
      (by decide) (by decide) v
  · exact three_interval_restricted_witnesses_of_carriers hn manyItems v
      (exists_disjoint_pool_carriers atLeastTwo manyItems)


end FairDivision.BF.Addendum.ItemsThreeWitnessFeasibility
