import BalancedFairDivision.Addendum.ItemsThreePoolBases
import BalancedFairDivision.Addendum.ItemsThreePoolScoreExtension
import FairDivision.Topology.SimplexOneSkeletonMap
import Mathlib.Analysis.Convex.PathConnected

/-! Paste compatible score paths on the one-skeleton of the pool order complex. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ItemsThreePoolSkeletonScore

open ItemsThreeModel ItemsThreePoolBases FairDivision.Topology.FiniteOrderComplex ItemsThreePoolSupport
open ItemsThreePoolScoreExtension FairDivision.Topology FairDivision.Topology.NerveConnectivity

theorem oneSkeleton_of_pool_edges {n m q : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (base : ∀ pool : Pool m (q - 1), PoolBase pool)
    (edges : ∀ {small large : Pool m (q - 1)}, small ≤ large →
      ∃ path : Path (baseValues v (base small).val) (baseValues v (base large).val),
        ∀ t owner, PoolChoice v owner (path t) large) :
    ∃ score : C(simplicialRealization (PoolSkeleton (Pool m (q - 1))), Fin n → ℝ),
      ∀ x, SupportsPoolChoices (q := q) v (finiteSimplexSupport x.val) (score x) := by
  classical
  let V := Pool m (q - 1)
  let value (p : V) : Fin n → ℝ := baseValues v (base p).val
  have paths (a b : V) : ∃ path : Path (value a) (value b),
      ∀ top : V, a ≤ top → b ≤ top → (a ≤ b ∨ b ≤ a) →
        ∀ t owner, PoolChoice v owner (path t) top := by
    by_cases increasing : a ≤ b
    · obtain ⟨path, hasWitnesses⟩ := edges increasing
      exact ⟨path, fun _ _ bTop _ t owner => poolChoice_mono bTop (hasWitnesses t owner)⟩
    by_cases decreasing : b ≤ a
    · obtain ⟨reverse, hasWitnesses⟩ := edges decreasing
      refine ⟨reverse.symm, ?_⟩
      intro top aTop _ _ t owner
      have inRange : reverse.symm t ∈ Set.range reverse := by
        rw [← Path.symm_range]
        exact Set.mem_range_self t
      obtain ⟨s, atS⟩ := inRange
      rw [← atS]
      exact poolChoice_mono aTop (hasWitnesses s owner)
    exact ⟨Path.segment (value a) (value b), fun _ _ _ comparable =>
      (comparable.elim increasing decreasing).elim⟩
  choose edge edgeValid using paths
  obtain ⟨score, _, onFace⟩ := exists_simplexOneSkeletonMap_with_vertices value edge
  let includeSmall : C(simplicialRealization (PoolSkeleton V), SmallSupportSimplex V 2) :=
    ⟨fun x => ⟨x.val, x.property.2.2⟩, continuous_subtype_val.subtype_mk _⟩
  refine ⟨score.comp includeSmall, ?_⟩
  intro x
  have nonempty := finiteSimplexSupport_nonempty x.val
  refine ⟨nonempty, ?_⟩
  intro face top _ above owner
  let F : SimplexSmallFace V := ⟨finiteSimplexSupport x.val, nonempty, x.property.2.2⟩
  let ends := smallFaceEndpoints F
  have inFace : (includeSmall x).val ∈ simplexSupportFace F.val := Finset.Subset.rfl
  have first : ends.first ∈ finiteSimplexSupport x.val := by
    change ends.first ∈ F.val
    rw [ends.face_eq]
    simp
  have second : ends.second ∈ finiteSimplexSupport x.val := by
    change ends.second ∈ F.val
    rw [ends.face_eq]
    simp
  have comparable := ((mem_orderComplex_iff _).mp face).2 _ first _ second
  change PoolChoice v owner (score (includeSmall x)) top
  rw [onFace F (includeSmall x) inFace]
  exact edgeValid ends.first ends.second top (above _ first) (above _ second) comparable _ owner


end FairDivision.BF.Addendum.ItemsThreePoolSkeletonScore
