import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnInteriorNeighbor
import Algorithms.Complexity.Kuhn.CircuitWitnesses.SpernerKuhnExtremeNeighbor

/-!
# Unified finite Kuhn-facet neighbor operation

A top cell is encoded by its bounded base and a finite permutation. The
operation dispatches to the adjacent permutation swap for middle facets, the
base shift for the zero facet, and the inverse base shift for the last facet.
Returning `none` means the attempted move exits the nonnegative simplex.
The directed door orientation and binary circuit compiler remain separate.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- The neighboring Kuhn top cell across a specified facet, if its reflected
vertex remains in the simplex. -/
def kuhnFacetNeighbor? {d q : ℕ}
    (c : Cell (d + 1) q) (m : Fin (d + 2)) : Option (Cell (d + 1) q) :=
  if m = 0 then kuhnZeroFacetNeighbor? c
  else if m = Fin.last (d + 1) then kuhnLastFacetNeighbor? c
  else kuhnMiddleFacetNeighbor? c m

/-- Every returned cell is distinct and presents the same facet at some
vertex index. The index is the last, zero, or original index according to
the three local moves. -/
theorem kuhnFacetNeighbor?_sound {d q : ℕ}
    (c c' : Cell (d + 1) q) (m : Fin (d + 2))
    (h : kuhnFacetNeighbor? c m = some c') :
    c' ≠ c ∧ ∃ m' : Fin (d + 2),
      facetVerts c m = facetVerts c' m' := by
  unfold kuhnFacetNeighbor? at h
  split_ifs at h with hzero hlast
  · obtain ⟨hne, hf⟩ := kuhnZeroFacetNeighbor?_sound c c' h
    exact ⟨hne, Fin.last (d + 1), by simpa [hzero] using hf.symm⟩
  · obtain ⟨hne, hf⟩ := kuhnLastFacetNeighbor?_sound c c' h
    exact ⟨hne, 0, by simpa [hlast] using hf.symm⟩
  · obtain ⟨hne, hf⟩ := kuhnMiddleFacetNeighbor?_sound c c' m h
    exact ⟨hne, m, hf.symm⟩

/-- The local operation finds every distinct cell sharing the requested
facet. Thus `none` means that facet has no second top cell in this Kuhn
triangulation. -/
theorem kuhnFacetNeighbor?_complete {d q : ℕ}
    (c c' : Cell (d + 1) q) (m m' : Fin (d + 2))
    (hfacet : facetVerts c m = facetVerts c' m') (hne : c' ≠ c) :
    kuhnFacetNeighbor? c m = some c' := by
  by_cases hzero : m = 0
  · subst m
    simpa [kuhnFacetNeighbor?] using
      kuhnZeroFacetNeighbor?_complete c c' m' hfacet hne
  by_cases hlast : m = Fin.last (d + 1)
  · subst m
    simpa [kuhnFacetNeighbor?, hzero] using
      kuhnLastFacetNeighbor?_complete c c' m' hfacet hne
  have hm0 : 0 < m.val := by
    have hne0 : m.val ≠ 0 := by
      intro h
      exact hzero (Fin.ext h)
    omega
  have hmlt : m.val < d + 1 := by
    have hneLast : m.val ≠ d + 1 := by
      intro h
      apply hlast
      apply Fin.ext
      simpa using h
    have := m.isLt
    omega
  simpa [kuhnFacetNeighbor?, hzero, hlast] using
    kuhnMiddleFacetNeighbor?_complete c c' m m' hm0 hmlt hfacet hne


end FairDivision.FE
