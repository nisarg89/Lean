import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnOneSource

/-!
# External door at the one-dimensional Sperner source

The source cell's zero facet is the corner of color zero, hence a door
for every proper one-dimensional Sperner coloring.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN SpernerND

/-- The source cell's zero facet is the corner opposite color one. -/
theorem kuhnOneSourceCell_facet_zero (q : ℕ) (hq : 0 < q) :
    facetVerts (kuhnOneSourceCell q hq) 0 = {corner 1 q 0} := by
  change (Finset.univ.erase (0 : Fin 2)).image
    (kuhnOneSourceCell q hq).vertex = {corner 1 q 0}
  have hs : (Finset.univ : Finset (Fin 2)).erase 0 = {Fin.last 1} := by decide
  rw [hs, Finset.image_singleton, kuhnOneSourceCell_vertex_last]

/-- Proper coloring forces the color-zero corner to have color zero. -/
theorem kuhnOneSource_corner_color (q : ℕ) (hq : 0 < q)
    (C : SpernerColoring 1 q) :
    C.color (corner 1 q 0) = 0 := by
  have hpos := C.proper (corner 1 q 0) (C.color (corner 1 q 0)) rfl
  generalize hcol : C.color (corner 1 q 0) = col
  fin_cases col
  · rfl
  · have hbad : 0 < (corner 1 q 0).1 (1 : Fin 2) := by
      simpa [hcol] using hpos
    simpa using hbad

/-- The source cell has a genuine external low-color door. -/
theorem kuhnOneSource_zero_door (q : ℕ) (hq : 0 < q)
    (C : SpernerColoring 1 q) :
    isDoor C.color (facetVerts (kuhnOneSourceCell q hq) 0) := by
  rw [kuhnOneSourceCell_facet_zero]
  refine ⟨by simp, ?_⟩
  rw [Finset.image_singleton, kuhnOneSource_corner_color q hq C]
  decide

end FairDivision.FE
