import BalancedFairDivision.Addendum.ThreeAgentRoundingClassification
import FairDivision.Topology.FiniteSimplexSegment
import FairDivision.Topology.NerveConnectivity.NullHomotopyZero
import FairDivision.Topology.NerveConnectivity.SimplicialCover

/-! Finite walks give paths through the clique realization of a rounding graph. -/

set_option autoImplicit false
set_option linter.deprecated false

namespace FairDivision.BF.Addendum.SmallThreeFlagPaths

open FairDivision.Topology FairDivision.Topology.NerveConnectivity
open ThreeAgentRoundingClassification
open scoped Classical unitInterval

variable {V : Type*} [Fintype V] [DecidableEq V]

def flagOn (adjacent : V → V → Bool) (vertices : List V) : PreAbstractSimplicialComplex V where
  faces := {F | F.Nonempty ∧ (∀ v ∈ F, v ∈ vertices) ∧
    (F : Set V).Pairwise (fun v w => adjacent v w = true)}
  isRelLowerSet_faces := by
    intro _ hF
    refine ⟨hF.1, fun _ subset nonempty => ⟨nonempty, ?_, ?_⟩⟩
    · exact fun v member => hF.2.1 v (subset member)
    · exact hF.2.2.mono subset

private theorem segment_joined {K : PreAbstractSimplicialComplex V} (x y : stdSimplex ℝ V)
    (support : finiteSimplexSupport x ∪ finiteSimplexSupport y ∈ K) :
    JoinedIn (simplicialRealization K) x y := by
  let segment : Path x y :=
    ⟨⟨fun t => finiteSimplexSegment x y t,
      finiteSimplexSegment_continuous.comp (continuous_id.prodMk
        (show Continuous (fun _ : I => (x, y)) from continuous_const))⟩,
      finiteSimplexSegment_zero x y, finiteSimplexSegment_one x y⟩
  refine ⟨segment, fun t => ?_⟩
  refine (K.isRelLowerSet_faces support).2 ?_ (finiteSimplexSupport_nonempty _)
  intro v hv
  have hv' : v ∈ finiteSimplexSupport (finiteSimplexSegment x y t) := hv
  have member := finiteSimplexSegment_support_subset x y t hv'
  simpa only [Finset.mem_union] using member

theorem rooted_flag_pathConnected (adjacent : V → V → Bool) (vertices : List V)
    (symm : ∀ a b, adjacent a b = adjacent b a)
    (rooted : Rooted adjacent vertices) :
    NullConnectedSpace 0 (simplicialRealization (flagOn adjacent vertices)) := by
  apply (nullConnectedSet_zero_iff_isPathConnected _).mpr
  obtain ⟨root, hroot, visit⟩ := rooted
  let point (v : V) := stdSimplex.vertex (S := ℝ) v
  have pointMem (v : V) (hv : v ∈ vertices) : point v ∈ simplicialRealization (flagOn adjacent vertices) := by
    change finiteSimplexSupport (stdSimplex.vertex (S := ℝ) v) ∈ flagOn adjacent vertices
    rw [finiteSimplexSupport_vertex]
    change ({v} : Finset V).Nonempty ∧ (∀ a ∈ ({v} : Finset V), a ∈ vertices) ∧
      (({v} : Finset V) : Set V).Pairwise (fun a b => adjacent a b = true)
    simp [hv, Set.Pairwise]
  have move {u v : V} (hu : u ∈ vertices) (hv : v ∈ vertices) (edge : adjacent u v = true) :
      JoinedIn (simplicialRealization (flagOn adjacent vertices)) (point u) (point v) := by
    apply segment_joined
    change finiteSimplexSupport (stdSimplex.vertex (S := ℝ) u) ∪
      finiteSimplexSupport (stdSimplex.vertex (S := ℝ) v) ∈ flagOn adjacent vertices
    rw [finiteSimplexSupport_vertex, finiteSimplexSupport_vertex]
    refine ⟨Finset.union_nonempty.mpr (Or.inl (Finset.singleton_nonempty _)), ?_, ?_⟩
    · intro w hw
      simp only [Finset.mem_union, Finset.mem_singleton] at hw
      exact hw.elim (fun same => same ▸ hu) (fun same => same ▸ hv)
    · intro a ha b hb different
      have ha' : a = u ∨ a = v := by simpa only [Finset.mem_coe, Finset.mem_union, Finset.mem_singleton] using ha
      have hb' : b = u ∨ b = v := by simpa only [Finset.mem_coe, Finset.mem_union, Finset.mem_singleton] using hb
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
      · exact (different rfl).elim
      · exact edge
      · exact (symm _ _).trans edge
      · exact (different rfl).elim
  have walkPath {v : V} (walk : WalkWithin adjacent vertices root v) :
      v ∈ vertices ∧ JoinedIn (simplicialRealization (flagOn adjacent vertices))
        (point root) (point v) := by
    induction walk with
    | start member => exact ⟨member, JoinedIn.refl (pointMem _ member)⟩
    | step _ next edge ih => exact ⟨next, ih.2.trans (move ih.1 next edge)⟩
  refine ⟨point root, pointMem root hroot, ?_⟩
  intro x hx
  have support : finiteSimplexSupport x ∈ flagOn adjacent vertices := hx
  obtain ⟨v, hv⟩ := finiteSimplexSupport_nonempty x
  have vMem : v ∈ vertices := support.2.1 v hv
  apply (walkPath (visit v vMem)).2.trans
  apply segment_joined
  change finiteSimplexSupport (stdSimplex.vertex (S := ℝ) v) ∪ finiteSimplexSupport x ∈
    flagOn adjacent vertices
  rwa [finiteSimplexSupport_vertex,
    Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr hv)]


end FairDivision.BF.Addendum.SmallThreeFlagPaths
