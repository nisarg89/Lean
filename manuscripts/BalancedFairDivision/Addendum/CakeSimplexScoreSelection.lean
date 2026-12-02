import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.LocallyFinite

/-! # Piecewise barycentric score selection for the two-item argument -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.CakeSimplexScoreSelection

open scoped BigOperators

/-- A realization specified by closed simplex carriers and local barycentric coordinates.
Coordinates are zero off the simplex's vertex set, so overlap agreement includes vanishing
on vertices outside the shared face. -/
structure Realization (Point Simplex Vertex : Type*) [TopologicalSpace Point] where
  carrier : Simplex → Set Point
  vertices : Simplex → Finset Vertex
  vertexPoint : Vertex → Point
  weight : Simplex → Point → Vertex → ℝ
  closed_carrier : ∀ simplex, IsClosed (carrier simplex)
  covers : ∀ point, ∃ simplex, point ∈ carrier simplex
  continuous_weight : ∀ simplex vertex,
    ContinuousOn (fun point => weight simplex point vertex) (carrier simplex)
  zero_off : ∀ simplex point, point ∈ carrier simplex →
    ∀ vertex, vertex ∉ vertices simplex → weight simplex point vertex = 0
  nonneg : ∀ simplex point, point ∈ carrier simplex →
    ∀ vertex ∈ vertices simplex, 0 ≤ weight simplex point vertex
  sum_eq_one : ∀ simplex point, point ∈ carrier simplex →
    ∑ vertex ∈ vertices simplex, weight simplex point vertex = 1
  agree : ∀ left right point, point ∈ carrier left → point ∈ carrier right →
    ∀ vertex, weight left point vertex = weight right point vertex
  vertex_mem : ∀ simplex vertex, vertex ∈ vertices simplex → vertexPoint vertex ∈ carrier simplex
  vertex_weight : ∀ simplex vertex, vertex ∈ vertices simplex →
    weight simplex (vertexPoint vertex) vertex = 1
  other_vertex_weight : ∀ simplex vertex, vertex ∈ vertices simplex →
    ∀ other ∈ vertices simplex, other ≠ vertex → weight simplex (vertexPoint vertex) other = 0

variable {Point Simplex Vertex : Type*} [TopologicalSpace Point] [Finite Simplex] [Fintype Vertex]

/-- Choose a single score per vertex from the intersection of its incident intervals.
The interpolation matches those scores at the vertices and belongs to the assigned interval
everywhere on each closed carrier, including on shared faces. -/
theorem exists_continuous_score_selection (realization : Realization Point Simplex Vertex)
    (allowed : Simplex → Set ℝ) (hconvex : ∀ simplex, Convex ℝ (allowed simplex))
    (hvertex : ∀ vertex, ∃ score : ℝ,
      ∀ simplex, vertex ∈ realization.vertices simplex → score ∈ allowed simplex) :
    ∃ (score : Vertex → ℝ) (selection : Point → ℝ), Continuous selection ∧
      (∀ simplex vertex, vertex ∈ realization.vertices simplex →
        score vertex ∈ allowed simplex ∧ selection (realization.vertexPoint vertex) = score vertex) ∧
      ∀ simplex point, point ∈ realization.carrier simplex →
        selection point = (∑ vertex ∈ realization.vertices simplex,
          realization.weight simplex point vertex * score vertex) ∧
        selection point ∈ allowed simplex := by
  classical
  choose score hscore using hvertex
  choose index hindex using realization.covers
  let localScore (simplex : Simplex) (point : Point) : ℝ :=
    ∑ vertex, realization.weight simplex point vertex * score vertex
  let selection (point : Point) : ℝ := localScore (index point) point
  have hlocal : ∀ simplex point, point ∈ realization.carrier simplex →
      selection point = localScore simplex point := by
    intro simplex point hpoint
    unfold selection localScore
    exact Finset.sum_congr rfl fun vertex _ =>
      congrArg (fun weight => weight * score vertex)
        (realization.agree (index point) simplex point (hindex point) hpoint vertex)
  have hformula : ∀ simplex point, point ∈ realization.carrier simplex →
      selection point = ∑ vertex ∈ realization.vertices simplex,
        realization.weight simplex point vertex * score vertex := by
    intro simplex point hpoint
    rw [hlocal simplex point hpoint]
    exact (Finset.sum_subset (Finset.subset_univ _) fun vertex _ hnot => by
      rw [realization.zero_off simplex point hpoint vertex hnot, zero_mul]).symm
  refine ⟨score, selection, ?_, ?_, ?_⟩
  · refine (locallyFinite_of_finite realization.carrier).continuous ?_ realization.closed_carrier ?_
    · exact Set.eq_univ_of_forall fun point => Set.mem_iUnion.mpr ⟨index point, hindex point⟩
    · intro simplex
      have hc : ContinuousOn (localScore simplex) (realization.carrier simplex) :=
        continuousOn_finsetSum _ fun vertex _ =>
          (realization.continuous_weight simplex vertex).mul continuousOn_const
      exact hc.congr (hlocal simplex)
  · intro simplex vertex hvertexMem
    refine ⟨hscore vertex simplex hvertexMem, ?_⟩
    rw [hformula simplex _ (realization.vertex_mem simplex vertex hvertexMem),
      Finset.sum_eq_single vertex, realization.vertex_weight simplex vertex hvertexMem, one_mul]
    · intro other hother hne
      rw [realization.other_vertex_weight simplex vertex hvertexMem other hother hne, zero_mul]
    · exact fun hnot => (hnot hvertexMem).elim
  · intro simplex point hpoint
    have hsum := hformula simplex point hpoint
    refine ⟨hsum, ?_⟩
    rw [hsum]
    simpa only [smul_eq_mul] using (hconvex simplex).sum_mem
      (realization.nonneg simplex point hpoint) (realization.sum_eq_one simplex point hpoint)
      (fun vertex hv => hscore vertex simplex hv)

end FairDivision.BF.Addendum.CakeSimplexScoreSelection
