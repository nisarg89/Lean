import FairDivision.Topology.ConstrainedNecklace.FavoriteMatching
import BalancedFairDivision.Addendum.HeterogeneousTwoContinuousScore
import BalancedFairDivision.Addendum.ItemsTwoPointwiseWitnesses

/-! Balanced two-interval EF[2,2] with witnesses in the fixed query family. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.HeterogeneousTwoRestrictedWitnesses

open FairDivision.Topology.ConstrainedNecklace.FavoriteMatching
open HeterogeneousTwoContinuousScore ItemsTwoPointwiseWitnesses

/-- At a prime-power agent count, arbitrary valuations have a balanced two-interval
EF[2,2] allocation with two-interval deletion residuals of sizes `q-1`, `q-2`, or `q-3`. -/
theorem two_deletion_restricted_witnesses {n m : ℕ} (hn : IsPrimePowerAgentCount n)
    (v : Fin n → Finset (Fin m) → ℝ) : RestrictedWitnessFeasible 2 2 v := by
  obtain ⟨p, exponent, prime, positive, rfl⟩ := hn
  letI : Fact p.Prime := ⟨prime⟩
  have agentsPositive : 0 < p ^ exponent := pow_pos prime.pos _
  by_cases fewItems : m ≤ p ^ exponent
  · exact restrictedWitnessFeasible_of_items_le_agents agentsPositive fewItems (by decide)
      (by decide) v
  have enoughItems : p ^ exponent ≤ m := (lt_of_not_ge fewItems).le
  obtain ⟨score, bracket, relabelScore⟩ := exists_two_deletion_scores enoughItems v
  obtain ⟨point, assignment, favorite⟩ :=
    exists_favorite_matching_primePower (p := p) (r := exponent) positive score relabelScore
  exact restrictedWitnessFeasible_of_favorite_scores agentsPositive point v
    (fun observer position => score observer point position) assignment
    (fun observer position => bracket observer point position) favorite


end FairDivision.BF.Addendum.HeterogeneousTwoRestrictedWitnesses
