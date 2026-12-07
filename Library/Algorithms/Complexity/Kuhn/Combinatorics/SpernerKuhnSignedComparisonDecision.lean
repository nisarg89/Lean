import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnSignedColorComparison
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDoorSelect

/-!
# Direct pair-comparison decision for signed Kuhn facets

The signed incidence is zero off doors. On a door it equals the two finite
pair-comparison products for the cell permutation and facet colors, multiplied
by the deletion-index parity. This defines the same positive/negative door
scans without evaluating a determinant or Mathlib's abstract permutation
sign. A uniform Turing-machine step bound remains separate.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN
open SpernerND

/-- Direct finite arithmetic signed-facet expression, with zero for a
non-door. The door test is a decidable finite-set equality. -/
def kuhnSignedFacetComparison {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (m : Fin (d + 1)) : ℤ :=
  if isDoor color (facetVerts c m) then
    kuhnSignedFacetColorComparison color c m
  else 0

/-- The direct expression agrees with the original determinant-based sign
on every candidate facet. -/
theorem kuhnSignedFacet_eq_comparison {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (m : Fin (d + 1)) :
    kuhnSignedFacet color c m = kuhnSignedFacetComparison color c m := by
  by_cases hdoor : isDoor color (facetVerts c m)
  · simp only [kuhnSignedFacetComparison, if_pos hdoor]
    exact kuhnSignedFacet_eq_colorComparison_of_door color c m hdoor
  · have hz : kuhnSignedFacet color c m = 0 := by
      by_contra h
      exact hdoor ((kuhnSignedFacet_ne_zero_iff_door color c m).mp h)
    simp only [kuhnSignedFacetComparison, if_neg hdoor, hz]

/-- Positive doors selected by the comparison expression. -/
def kuhnPositiveDoorComparison? {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q) :
    Option (Fin (d + 1)) :=
  (List.finRange (d + 1)).find?
    (fun m => decide (0 < kuhnSignedFacetComparison color c m))

/-- Negative doors selected by the comparison expression. -/
def kuhnNegativeDoorComparison? {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q) :
    Option (Fin (d + 1)) :=
  (List.finRange (d + 1)).find?
    (fun m => decide (kuhnSignedFacetComparison color c m < 0))

/-- The direct positive scan exactly agrees with the existing door scan. -/
theorem kuhnPositiveDoorComparison?_eq {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q) :
    kuhnPositiveDoorComparison? color c = kuhnPositiveDoor? color c := by
  simp only [kuhnPositiveDoorComparison?, kuhnPositiveDoor?]
  simp_rw [← kuhnSignedFacet_eq_comparison color c]

/-- The direct negative scan exactly agrees with the existing door scan. -/
theorem kuhnNegativeDoorComparison?_eq {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q) :
    kuhnNegativeDoorComparison? color c = kuhnNegativeDoor? color c := by
  simp only [kuhnNegativeDoorComparison?, kuhnNegativeDoor?]
  simp_rw [← kuhnSignedFacet_eq_comparison color c]

end FairDivision.FE
