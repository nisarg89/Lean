import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceLiftUnique
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFacetNeighbor

/-!
# A lifted face has no same-dimensional neighbor at its zero facet

The upper lift is the unique maximal cell incident to that facet; the
finite neighbor operation therefore returns none. This rules out a
competing lateral move when a directed path uses the vertical door.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- The zero facet of a lifted cell has no same-dimensional Kuhn neighbor. -/
theorem kuhnFaceLiftCell_zero_neighbor_none {d q : ℕ}
    (c : Cell (d + 1) q) :
    kuhnFacetNeighbor? (kuhnFaceLiftCell c) 0 = none := by
  cases h : kuhnFacetNeighbor? (kuhnFaceLiftCell c) 0 with
  | none => rfl
  | some c' =>
      obtain ⟨hne, m, hf⟩ :=
        kuhnFacetNeighbor?_sound (kuhnFaceLiftCell c) c' 0 h
      have heq := kuhnFaceLiftCell_unique_incident c c' m hf
      exact False.elim (hne heq)

end FairDivision.FE
