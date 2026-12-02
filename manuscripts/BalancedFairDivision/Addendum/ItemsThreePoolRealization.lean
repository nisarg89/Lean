import BalancedFairDivision.Addendum.CakeSimplexScoreSelection
import FairDivision.Topology.NerveConnectivity.ClosedRealization

/-!
# Closed realization of the pool order complex

For a finite preorder `Pool`, the order complex has the nonempty chains as faces.
Its realization is the set of probability vectors on `Pool` whose support is a chain.
Each chain `F` carries the closed coordinate face `{x | x q = 0 for q ∉ F}` of this
realization, and the weights are the ambient coordinates.

The realization is taken inside the realized complex and not the full probability
simplex on `Pool`. On the full simplex, `covers` fails: for the discrete order on three
pools, the barycenter has support of size three, which is not a chain and lies in no
carrier.

`exists_pool_score` applies `exists_continuous_score_selection` to this realization. It gives
continuous scores that take the prescribed values at the pool vertices and lie in the
coordinate-interval hull of the target values on every chain carrier.
-/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ItemsThreePoolRealization

open FairDivision.Topology FairDivision.Topology.NerveConnectivity
open FairDivision.BF.Addendum.CakeSimplexScoreSelection

/-- Faces of the order complex of a preorder: nonempty finite chains. -/
def poolOrderComplex (Pool : Type*) [Preorder Pool] : PreAbstractSimplicialComplex Pool where
  faces := {F | F.Nonempty ∧ ∀ x ∈ F, ∀ y ∈ F, x ≤ y ∨ y ≤ x}
  isRelLowerSet_faces := by
    intro F hF
    refine ⟨hF.1, ?_⟩
    intro G hGF hG
    refine ⟨hG, ?_⟩
    intro x hx y hy
    exact hF.2 x (hGF hx) y (hGF hy)

theorem mem_poolOrderComplex_iff {Pool : Type*} [Preorder Pool] (F : Finset Pool) :
    F ∈ poolOrderComplex Pool ↔ F.Nonempty ∧ ∀ x ∈ F, ∀ y ∈ F, x ≤ y ∨ y ≤ x :=
  Iff.rfl

/-- The realization of the order complex inside the probability simplex on `Pool`. -/
abbrev PoolPoint (Pool : Type*) [Fintype Pool] [Preorder Pool] :=
  ↥(simplicialRealization (poolOrderComplex Pool))

/-- The faces of the realized order complex. -/
abbrev PoolFace (Pool : Type*) [Preorder Pool] :=
  ↥(poolOrderComplex Pool).faces

variable {Pool : Type*} [Fintype Pool] [Preorder Pool] [DecidableEq Pool]

omit [Preorder Pool] [DecidableEq Pool] in
theorem coord_eq_zero_of_not_mem_support (x : stdSimplex ℝ Pool) {q : Pool}
    (hq : q ∉ finiteSimplexSupport x) : x.1 q = 0 := by
  have hnot : ¬ 0 < x.1 q := fun hpos => hq ((mem_finiteSimplexSupport_iff x q).2 hpos)
  exact le_antisymm (le_of_not_gt hnot) (x.2.1 q)

/-- The closed coordinate face of the realization spanned by a chain. -/
def poolCarrier (F : PoolFace Pool) : Set (PoolPoint Pool) :=
  Subtype.val ⁻¹' coordinateFace F.1

theorem poolCarrier_isClosed (F : PoolFace Pool) : IsClosed (poolCarrier F) :=
  (coordinateFace_isClosed F.1).preimage continuous_subtype_val

omit [Preorder Pool] in
theorem vertex_coord_ne (p q : Pool) (h : q ≠ p) :
    (stdSimplex.vertex (S := ℝ) p).1 q = 0 := by
  simp [stdSimplex.vertex_coe, Pi.single_apply, h]

omit [Preorder Pool] in
theorem vertex_coord_self (p : Pool) : (stdSimplex.vertex (S := ℝ) p).1 p = 1 := by
  simp [stdSimplex.vertex_coe]

theorem vertex_mem_poolRealization (p : Pool) :
    stdSimplex.vertex (S := ℝ) p ∈ simplicialRealization (poolOrderComplex Pool) := by
  classical
  show finiteSimplexSupport (stdSimplex.vertex (S := ℝ) p) ∈ poolOrderComplex Pool
  rw [finiteSimplexSupport_vertex p, mem_poolOrderComplex_iff]
  exact ⟨Finset.singleton_nonempty p, fun x hx y hy => by
    rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy]
    exact Or.inl le_rfl⟩

/-- The vertex of the realization at a pool. -/
def poolVertexPoint (p : Pool) : PoolPoint Pool :=
  ⟨stdSimplex.vertex (S := ℝ) p, vertex_mem_poolRealization p⟩

/-- The realized order complex, with closed chain carriers and ambient coordinate weights. -/
noncomputable def poolRealization (Pool : Type*) [Fintype Pool] [Preorder Pool] [DecidableEq Pool] :
    Realization (PoolPoint Pool) (PoolFace Pool) Pool where
  carrier := poolCarrier
  vertices F := F.1
  vertexPoint := poolVertexPoint
  weight _ x p := x.1.1 p
  closed_carrier := poolCarrier_isClosed
  covers x :=
    ⟨⟨finiteSimplexSupport x.1, x.2⟩, fun q hq => coord_eq_zero_of_not_mem_support x.1 hq⟩
  continuous_weight _ p :=
    ((continuous_apply p).comp (continuous_subtype_val.comp continuous_subtype_val)).continuousOn
  zero_off _ x hx q hq := hx q hq
  nonneg _ x _ v _ := x.1.2.1 v
  sum_eq_one F x hx :=
    (Finset.sum_subset (Finset.subset_univ F.1) fun q _ hq => hx q hq).trans x.1.2.2
  agree _ _ _ _ _ _ := rfl
  vertex_mem F p hp q hq := vertex_coord_ne p q fun h => hq (by rw [h]; exact hp)
  vertex_weight _ p _ := vertex_coord_self p
  other_vertex_weight _ p _ other _ hne := vertex_coord_ne p other hne

theorem iInf_iSup_singleton (f : Pool → ℝ) (p : Pool) :
    (⨅ q : ↥({p} : Finset Pool), f q) = f p ∧ (⨆ q : ↥({p} : Finset Pool), f q) = f p := by
  have h : ∀ q : ↥({p} : Finset Pool), f q = f p := fun q => by
    rw [Finset.mem_singleton.1 q.2]
  have : Nonempty ↥({p} : Finset Pool) := ⟨⟨p, Finset.mem_singleton_self p⟩⟩
  constructor <;> simp [h]

/-- Continuous selection on the realized pool complex with prescribed vertex values. -/
theorem exists_pool_score (target : Pool → ℝ) :
    ∃ selection : PoolPoint Pool → ℝ, Continuous selection ∧
      (∀ p, selection (poolVertexPoint p) = target p) ∧
      ∀ (F : PoolFace Pool) (x : PoolPoint Pool), x ∈ poolCarrier F →
        selection x ∈ Set.Icc (⨅ q : F.1, target q) (⨆ q : F.1, target q) := by
  classical
  let allowed : PoolFace Pool → Set ℝ := fun F =>
    Set.Icc (⨅ q : F.1, target q) (⨆ q : F.1, target q)
  have hconvex : ∀ F, Convex ℝ (allowed F) := fun F => convex_Icc _ _
  have hvertex : ∀ p : Pool, ∃ score : ℝ, ∀ F : PoolFace Pool,
      p ∈ (poolRealization Pool).vertices F → score ∈ allowed F := by
    intro p
    refine ⟨target p, fun F hp => ?_⟩
    have hp' : p ∈ F.1 := hp
    exact ⟨ciInf_le (Set.finite_range (fun q : F.1 => target q)).bddBelow ⟨p, hp'⟩,
      le_ciSup (Set.finite_range (fun q : F.1 => target q)).bddAbove ⟨p, hp'⟩⟩
  obtain ⟨score, selection, hcont, hvert, hpoint⟩ :=
    exists_continuous_score_selection (poolRealization Pool) allowed hconvex hvertex
  refine ⟨selection, hcont, fun p => ?_, fun F x hx => (hpoint F x hx).2⟩
  let single : PoolFace Pool :=
    ⟨{p}, (mem_poolOrderComplex_iff _).2 ⟨Finset.singleton_nonempty p, fun x hx y hy => by
      rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy]
      exact Or.inl le_rfl⟩⟩
  have hmem : p ∈ (poolRealization Pool).vertices single := Finset.mem_singleton_self p
  obtain ⟨hallowed, hval⟩ := hvert single p hmem
  have hallowed' : score p ∈ Set.Icc
      (⨅ q : ↥({p} : Finset Pool), target q) (⨆ q : ↥({p} : Finset Pool), target q) := hallowed
  have : Nonempty ↥({p} : Finset Pool) := ⟨⟨p, Finset.mem_singleton_self p⟩⟩
  have hset : ∀ q : ↥({p} : Finset Pool), target q = target p := fun q => by
    rw [Finset.mem_singleton.1 q.2]
  simp only [hset, ciInf_const, ciSup_const, Set.mem_Icc] at hallowed'
  have hscore : score p = target p := le_antisymm hallowed'.2 hallowed'.1
  exact hval.trans hscore

/-- For each observer, a continuous score on the realized pool complex, with the prescribed
values at the pool vertices and coordinate-interval bounds on every chain carrier. -/
theorem exists_pool_score_family {Observer : Type*} (target : Observer → Pool → ℝ) :
    ∃ selection : Observer → PoolPoint Pool → ℝ, (∀ i, Continuous (selection i)) ∧
      (∀ i p, selection i (poolVertexPoint p) = target i p) ∧
      ∀ i (F : PoolFace Pool) (x : PoolPoint Pool), x ∈ poolCarrier F →
        selection i x ∈ Set.Icc (⨅ q : F.1, target i q) (⨆ q : F.1, target i q) := by
  choose selection hc hv hb using fun i => exists_pool_score (target i)
  exact ⟨selection, hc, hv, hb⟩

end FairDivision.BF.Addendum.ItemsThreePoolRealization
