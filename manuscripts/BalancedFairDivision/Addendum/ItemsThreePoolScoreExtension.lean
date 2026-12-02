import BalancedFairDivision.Addendum.ItemsThreePoolSupport
import FairDivision.Topology.FiniteSimplexSkeletonExtension

/-! Extend a witnessed edge score to every face of the pool order complex. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ItemsThreePoolScoreExtension

open ItemsThreeModel FairDivision.Topology.FiniteOrderComplex ItemsThreePoolSupport
open FairDivision.Topology FairDivision.Topology.NerveConnectivity

abbrev PoolSkeleton (V : Type*) [Preorder V] :=
  orderComplex V ⊓ finiteSimplexSkeleton V 2

theorem pool_scores_of_oneSkeleton {n m q : ℕ} (hn : 0 < n) (v : Fin n → Finset (Fin m) → ℝ)
    (edge : C(simplicialRealization (PoolSkeleton (Pool m (q - 1))), Fin n → ℝ))
    (valid : ∀ x, SupportsPoolChoices (q := q) v (finiteSimplexSupport x.val) (edge x)) :
    ∃ score : C(OrderPoint (Pool m (q - 1)), Fin n → ℝ),
      ∀ (face : OrderFace (Pool m (q - 1))) (x : OrderPoint (Pool m (q - 1)))
        (top : Pool m (q - 1)),
        x ∈ orderCarrier face → top ∈ face.val → (∀ p ∈ face.val, p ≤ top) →
        ∀ owner, PoolChoice v owner (score x) top := by
  let K := orderComplex (Pool m (q - 1))
  let A := PoolSkeleton (Pool m (q - 1))
  have contained : A ≤ K := inf_le_left
  have smallFaces (S : Finset (Pool m (q - 1))) (face : S ∈ K) (size : S.card ≤ 2) :
      S ∈ A :=
    ⟨face, ⟨((mem_orderComplex_iff S).mp face).1, size⟩⟩
  have closed := supportLocalMaxClosed_poolChoices (q := q) hn v
  obtain ⟨score, _, hscore⟩ := exists_supportLocal_complex_extension
    (SupportsPoolChoices (q := q) v) closed A K contained smallFaces edge valid
  refine ⟨score, ?_⟩
  intro face x top inside topMem above owner
  have supportInside : finiteSimplexSupport x.val ⊆ face.val := by
    intro p hp
    by_contra absent
    have zero : x.val.val p = 0 := inside p absent
    exact (ne_of_gt ((mem_finiteSimplexSupport_iff x.val p).mp hp)) zero
  exact (closed.mono supportInside (hscore x)).2 face.property top topMem above owner


end FairDivision.BF.Addendum.ItemsThreePoolScoreExtension
