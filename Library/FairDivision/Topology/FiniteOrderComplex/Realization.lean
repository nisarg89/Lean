import FairDivision.Topology.FiniteSimplexScoreSelection
import FairDivision.Topology.NerveConnectivity.ClosedRealization

/-!
# The finite order complex

Faces are the nonempty chains of a finite preorder. A point has barycentric
weights supported on a chain. Each chain gives a closed carrier, with the
ambient coordinates as weights. Linear interpolation takes any scalar values
at the vertices to a continuous function bounded by their ranges on each chain.
-/

set_option autoImplicit false

namespace FairDivision.Topology.FiniteOrderComplex

open FairDivision.Topology FairDivision.Topology.NerveConnectivity
open FairDivision.Topology.FiniteSimplexScoreSelection

/-- Faces of the order complex of a preorder: nonempty finite chains. -/
def orderComplex (V : Type*) [Preorder V] : PreAbstractSimplicialComplex V where
  faces := {F | F.Nonempty ∧ ∀ x ∈ F, ∀ y ∈ F, x ≤ y ∨ y ≤ x}
  isRelLowerSet_faces := by
    intro F hF
    refine ⟨hF.1, ?_⟩
    intro G hGF hG
    refine ⟨hG, ?_⟩
    intro x hx y hy
    exact hF.2 x (hGF hx) y (hGF hy)

theorem mem_orderComplex_iff {V : Type*} [Preorder V] (F : Finset V) :
    F ∈ orderComplex V ↔ F.Nonempty ∧ ∀ x ∈ F, ∀ y ∈ F, x ≤ y ∨ y ≤ x :=
  Iff.rfl

/-- The realization of the order complex inside the probability simplex on the preorder. -/
abbrev OrderPoint (V : Type*) [Fintype V] [Preorder V] :=
  ↥(simplicialRealization (orderComplex V))

/-- The faces of the realized order complex. -/
abbrev OrderFace (V : Type*) [Preorder V] :=
  ↥(orderComplex V).faces

variable {V : Type*} [Fintype V] [Preorder V] [DecidableEq V]

omit [Preorder V] [DecidableEq V] in
theorem coord_eq_zero_of_not_mem_support (x : stdSimplex ℝ V) {q : V}
    (hq : q ∉ finiteSimplexSupport x) : x.1 q = 0 := by
  have hnot : ¬ 0 < x.1 q := fun hpos => hq ((mem_finiteSimplexSupport_iff x q).2 hpos)
  exact le_antisymm (le_of_not_gt hnot) (x.2.1 q)

/-- The closed coordinate face of the realization spanned by a chain. -/
def orderCarrier (F : OrderFace V) : Set (OrderPoint V) :=
  Subtype.val ⁻¹' coordinateFace F.1

theorem orderCarrier_isClosed (F : OrderFace V) : IsClosed (orderCarrier F) :=
  (coordinateFace_isClosed F.1).preimage continuous_subtype_val

omit [Preorder V] in
theorem vertex_coord_ne (p q : V) (h : q ≠ p) :
    (stdSimplex.vertex (S := ℝ) p).1 q = 0 := by
  simp [stdSimplex.vertex_coe, Pi.single_apply, h]

omit [Preorder V] in
theorem vertex_coord_self (p : V) : (stdSimplex.vertex (S := ℝ) p).1 p = 1 := by
  simp [stdSimplex.vertex_coe]

theorem vertex_mem_orderRealization (p : V) :
    stdSimplex.vertex (S := ℝ) p ∈ simplicialRealization (orderComplex V) := by
  classical
  show finiteSimplexSupport (stdSimplex.vertex (S := ℝ) p) ∈ orderComplex V
  rw [finiteSimplexSupport_vertex p, mem_orderComplex_iff]
  exact ⟨Finset.singleton_nonempty p, fun x hx y hy => by
    rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy]
    exact Or.inl le_rfl⟩

/-- The vertex of the realization at a preorder element. -/
def orderVertexPoint (p : V) : OrderPoint V :=
  ⟨stdSimplex.vertex (S := ℝ) p, vertex_mem_orderRealization p⟩

/-- The realized order complex, with closed chain carriers and ambient coordinate weights. -/
noncomputable def orderRealization (V : Type*) [Fintype V] [Preorder V] [DecidableEq V] :
    Realization (OrderPoint V) (OrderFace V) V where
  carrier := orderCarrier
  vertices F := F.1
  vertexPoint := orderVertexPoint
  weight _ x p := x.1.1 p
  closed_carrier := orderCarrier_isClosed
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

theorem iInf_iSup_singleton (f : V → ℝ) (p : V) :
    (⨅ q : ↥({p} : Finset V), f q) = f p ∧ (⨆ q : ↥({p} : Finset V), f q) = f p := by
  have h : ∀ q : ↥({p} : Finset V), f q = f p := fun q => by
    rw [Finset.mem_singleton.1 q.2]
  have : Nonempty ↥({p} : Finset V) := ⟨⟨p, Finset.mem_singleton_self p⟩⟩
  constructor <;> simp [h]

/-- Continuous selection on the realized order complex with prescribed vertex values. -/
theorem exists_order_score (target : V → ℝ) :
    ∃ selection : OrderPoint V → ℝ, Continuous selection ∧
      (∀ p, selection (orderVertexPoint p) = target p) ∧
      ∀ (F : OrderFace V) (x : OrderPoint V), x ∈ orderCarrier F →
        selection x ∈ Set.Icc (⨅ q : F.1, target q) (⨆ q : F.1, target q) := by
  classical
  let allowed : OrderFace V → Set ℝ := fun F =>
    Set.Icc (⨅ q : F.1, target q) (⨆ q : F.1, target q)
  have hconvex : ∀ F, Convex ℝ (allowed F) := fun F => convex_Icc _ _
  have hvertex : ∀ p : V, ∃ score : ℝ, ∀ F : OrderFace V,
      p ∈ (orderRealization V).vertices F → score ∈ allowed F := by
    intro p
    refine ⟨target p, fun F hp => ?_⟩
    have hp' : p ∈ F.1 := hp
    exact ⟨ciInf_le (Set.finite_range (fun q : F.1 => target q)).bddBelow ⟨p, hp'⟩,
      le_ciSup (Set.finite_range (fun q : F.1 => target q)).bddAbove ⟨p, hp'⟩⟩
  obtain ⟨score, selection, hcont, hvert, hpoint⟩ :=
    exists_continuous_score_selection (orderRealization V) allowed hconvex hvertex
  refine ⟨selection, hcont, fun p => ?_, fun F x hx => (hpoint F x hx).2⟩
  let single : OrderFace V :=
    ⟨{p}, (mem_orderComplex_iff _).2 ⟨Finset.singleton_nonempty p, fun x hx y hy => by
      rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy]
      exact Or.inl le_rfl⟩⟩
  have hmem : p ∈ (orderRealization V).vertices single := Finset.mem_singleton_self p
  obtain ⟨hallowed, hval⟩ := hvert single p hmem
  have hallowed' : score p ∈ Set.Icc
      (⨅ q : ↥({p} : Finset V), target q) (⨆ q : ↥({p} : Finset V), target q) := hallowed
  have : Nonempty ↥({p} : Finset V) := ⟨⟨p, Finset.mem_singleton_self p⟩⟩
  have hset : ∀ q : ↥({p} : Finset V), target q = target p := fun q => by
    rw [Finset.mem_singleton.1 q.2]
  simp only [hset, ciInf_const, ciSup_const, Set.mem_Icc] at hallowed'
  have hscore : score p = target p := le_antisymm hallowed'.2 hallowed'.1
  exact hval.trans hscore

/-- For each observer, a continuous score on the realized order complex, with the prescribed
values at the vertices and coordinate-interval bounds on every chain carrier. -/
theorem exists_order_score_family {Observer : Type*} (target : Observer → V → ℝ) :
    ∃ selection : Observer → OrderPoint V → ℝ, (∀ i, Continuous (selection i)) ∧
      (∀ i p, selection i (orderVertexPoint p) = target i p) ∧
      ∀ i (F : OrderFace V) (x : OrderPoint V), x ∈ orderCarrier F →
        selection i x ∈ Set.Icc (⨅ q : F.1, target i q) (⨆ q : F.1, target i q) := by
  choose selection hc hv hb using fun i => exists_order_score (target i)
  exact ⟨selection, hc, hv, hb⟩

end FairDivision.Topology.FiniteOrderComplex
