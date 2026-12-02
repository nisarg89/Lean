import FairDivision.Topology.ConstrainedNecklace.FavoriteMatching
import BalancedFairDivision.Addendum.ItemsThreeFiniteCompletion
import BalancedFairDivision.Addendum.ItemsThreePoolScores
import BalancedFairDivision.Finite.PaddingArithmetic

/-! Produce restricted one-deletion witnesses from an equivariant pool carrier. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ItemsThreeRestrictedWitnesses

open ItemsThreeModel FairDivision.Topology.FiniteOrderComplex ItemsThreePoolScores ItemsThreeFiniteCompletion
open FairDivision.Topology.ConstrainedNecklace.Configuration
open FairDivision.Topology.ConstrainedNecklace.FavoriteMatching
open scoped BigOperators

theorem three_interval_restricted_witnesses_of_carriers {n m : ℕ}
    (hn : IsPrimePowerAgentCount n) (hm : n < m)
    (v : Fin n → Finset (Fin m) → ℝ)
    (carriers : ∃ row : Fin n → C(slice n, OrderPoint (Pool m (upperSize n m - 1))),
      (∀ (perm : Equiv.Perm (Fin n)) (point : slice n) position,
        row (perm position) ⟨relabel perm point.val, relabel_mem_slice perm point.property⟩ =
          row position point) ∧
      ∀ point : slice n,
        ∃ (face : Fin n → OrderFace (Pool m (upperSize n m - 1)))
          (top : Fin n → Pool m (upperSize n m - 1)),
          (∀ s, row s point ∈ orderCarrier (face s) ∧ top s ∈ (face s).val ∧
            ∀ p ∈ (face s).val, p ≤ top s) ∧
          (∀ s t, s ≠ t → Disjoint (top s).val.1 (top t).val.1) ∧
          (∑ s, ((top s).val.2 : ℕ)) ≤ n * upperSize n m - m) :
    RestrictedWitnessFeasible 3 1 v := by
  obtain ⟨p, r, pPrime, rPositive, rfl⟩ := hn
  letI : Fact p.Prime := ⟨pPrime⟩
  have agentsPositive : 0 < p ^ r := pow_pos pPrime.pos _
  have qLarge : 2 ≤ upperSize (p ^ r) m := upperSize_two_le_of_lt _ _ agentsPositive hm
  obtain ⟨row, equivariance, cover⟩ := carriers
  obtain ⟨poolScore, scoreValid⟩ := exists_pool_scores qLarge v
  let score (observer : Fin (p ^ r)) : C(slice (p ^ r), Fin (p ^ r) → ℝ) :=
    ⟨fun point position => poolScore (row position point) observer,
      continuous_pi fun position =>
        (continuous_apply observer).comp (poolScore.continuous.comp (row position).continuous)⟩
  have scoreEquivariance (observer : Fin (p ^ r)) (perm : Equiv.Perm (Fin (p ^ r)))
      (point : slice (p ^ r)) (position : Fin (p ^ r)) :
      score observer ⟨relabel perm point.val, relabel_mem_slice perm point.property⟩
        (perm position) = score observer point position :=
    congrArg (fun x => poolScore x observer) (equivariance perm point position)
  obtain ⟨point, assignment, favorite⟩ :=
    exists_favorite_matching_primePower (p := p) (r := r) rPositive score scoreEquivariance
  obtain ⟨face, top, atCarrier, disjointStocks, creditBudget⟩ := cover point
  let pools (owner : Fin (p ^ r)) := top (assignment owner)
  let values (owner : Fin (p ^ r)) := poolScore (row (assignment owner) point)
  refine three_interval_completion agentsPositive hm v pools values ?_ ?_ ?_ ?_
  · intro i j different
    exact disjointStocks (assignment i) (assignment j) (fun h => different (assignment.injective h))
  · exact (Equiv.sum_comp assignment (fun position => ((top position).val.2 : ℕ))).trans_le
      creditBudget
  · intro owner
    obtain ⟨inside, present, largest⟩ := atCarrier (assignment owner)
    exact scoreValid _ _ _ inside present largest owner
  · intro observer other
    exact favorite observer (assignment other)


end FairDivision.BF.Addendum.ItemsThreeRestrictedWitnesses
