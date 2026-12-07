import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnBoundaryDoor
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnOneSourceUnique
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnOneSourceDoor

/-!
# All one-dimensional external doors are the canonical source

A one-dimensional proper door with no lateral neighbor lies at the
color-zero corner. The unique Kuhn interval incident to that corner is the
previously compiled source cell. This excludes spurious bottom-boundary
End-of-Line endpoints.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN SpernerND

/-- Every one-dimensional door with no lateral neighbor is the canonical
source-cell door. -/
theorem kuhnOneBoundaryDoor_eq_source (q : ℕ) (hq : 0 < q)
    (C : SpernerColoring 1 q)
    (c : Cell 1 q) (m : Fin 2)
    (hdoor : isDoor C.color (facetVerts c m))
    (hnone : kuhnFacetNeighbor? c m = none) :
    c = kuhnOneSourceCell q hq ∧ m = 0 := by
  obtain ⟨hm, hface⟩ :=
    kuhnDoor_no_neighbor_zero_facet C c m hdoor hnone
  subst m
  have hmem : c.vertex (Fin.last 1) ∈ facetVerts c 0 := by
    unfold facetVerts
    exact Finset.mem_image_of_mem _
      (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩)
  have hzero : (c.vertex (Fin.last 1)).1 (1 : Fin 2) = 0 := by
    simpa using hface _ hmem
  have hsum : (c.vertex (Fin.last 1)).1 (0 : Fin 2) +
      (c.vertex (Fin.last 1)).1 (1 : Fin 2) = q := by
    have h := (c.vertex (Fin.last 1)).2
    change (∑ i : Fin 2, (c.vertex (Fin.last 1)).1 i) = q at h
    simpa [Fin.sum_univ_two] using h
  have hlast : (Fin.last 1 : Fin 2) = 1 := by decide
  rw [hlast] at hzero hsum
  have hcorner : c.vertex (Fin.last 1) = corner 1 q 0 := by
    rw [hlast]
    apply Pt.ext
    funext i
    fin_cases i <;> simp [corner_val] <;> omega
  have hfacet : facetVerts c 0 = {corner 1 q 0} := by
    change (Finset.univ.erase (0 : Fin 2)).image c.vertex = _
    have hs : (Finset.univ : Finset (Fin 2)).erase 0 =
        {Fin.last 1} := by decide
    rw [hs, Finset.image_singleton, hcorner]
  have hc : c = kuhnOneSourceCell q hq := by
    apply kuhnOneSource_unique_incident q hq c 0
    rw [kuhnOneSourceCell_facet_zero, hfacet]
  exact ⟨hc, rfl⟩

end FairDivision.FE
