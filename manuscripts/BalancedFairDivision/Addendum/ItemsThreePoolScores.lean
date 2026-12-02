import BalancedFairDivision.Addendum.ItemsThreePoolEdgeScore
import BalancedFairDivision.Addendum.ItemsThreePoolSkeletonScore

/-! Continuous pool scores with shared owner-specific comparisons and shortenings. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ItemsThreePoolScores

open ItemsThreeModel FairDivision.Topology.FiniteOrderComplex ItemsThreePoolBases
open ItemsThreePoolSupport ItemsThreePoolEdgeScore ItemsThreePoolSkeletonScore
open ItemsThreePoolScoreExtension
open FairDivision.Topology FairDivision.Topology.NerveConnectivity

theorem exists_pool_oneSkeleton_score {n m q : ℕ} (hq : 2 ≤ q)
    (v : Fin n → Finset (Fin m) → ℝ) :
    ∃ score : C(simplicialRealization (PoolSkeleton (Pool m (q - 1))), Fin n → ℝ),
      ∀ x, SupportsPoolChoices (q := q) v (finiteSimplexSupport x.val) (score x) := by
  let base : ∀ pool : Pool m (q - 1), PoolBase pool :=
    fun pool => Classical.choice (exists_poolBase pool)
  apply oneSkeleton_of_pool_edges v base
  intro small large included
  exact exists_pool_edge_score hq v included (base small) (base large)

/-- At each point of a pool chain, a single bundle for the chosen owner
certifies every lower comparison and that owner's upper comparison. -/
theorem exists_pool_scores {n m q : ℕ} (hq : 2 ≤ q) (v : Fin n → Finset (Fin m) → ℝ) :
    ∃ score : C(OrderPoint (Pool m (q - 1)), Fin n → ℝ),
      ∀ (face : OrderFace (Pool m (q - 1))) (x : OrderPoint (Pool m (q - 1)))
        (top : Pool m (q - 1)),
        x ∈ orderCarrier face → top ∈ face.val → (∀ p ∈ face.val, p ≤ top) →
        ∀ owner, PoolChoice v owner (score x) top := by
  by_cases hasAgents : 0 < n
  · obtain ⟨edge, valid⟩ := exists_pool_oneSkeleton_score hq v
    exact pool_scores_of_oneSkeleton hasAgents v edge valid
  · have empty : n = 0 := Nat.eq_zero_of_not_pos hasAgents
    subst n
    exact ⟨ContinuousMap.const _ (fun _ => 0), fun _ _ _ _ _ _ owner => owner.elim0⟩


end FairDivision.BF.Addendum.ItemsThreePoolScores
