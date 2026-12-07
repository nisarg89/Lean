import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceLiftFacet

/-!
# Uniqueness of the incident higher-dimensional Kuhn cell

The explicit lift has a zero-facet on the old boundary. A reflected
shift across this facet would put one unit of negative mass in the new
final coordinate, so CRNT's extreme-facet rigidity leaves the lift as
the only incident maximal cell.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- The reflected zero-facet neighbor is invalid at the new coordinate. -/
theorem not_shiftValid_kuhnFaceLiftCell {d q : ℕ}
    (c : Cell (d + 1) q) :
    ¬ ShiftValid (kuhnFaceLiftCell c) := by
  intro h
  have hv := h (Fin.last (d + 2))
  have hcoord :
      ((kuhnFaceLiftCell c).vertex 1).1 (Fin.last (d + 2)) = 0 := by
    have heq := congrArg
      (fun p : Pt (d + 2) q => p.1 (Fin.last (d + 2)))
      (kuhnFaceLiftCell_vertex_succ c (0 : Fin (d + 2)))
    simpa using heq
  have hne : (Fin.last (d + 2) : Fin (d + 3)) ≠ 0 := by
    intro heq
    have hval := congrArg Fin.val heq
    simp only [Fin.val_last, Fin.val_zero] at hval
    omega
  simp [ShiftValid, hcoord, hne] at hv

/-- Any maximal Kuhn cell meeting the explicit lift's zero-facet is
that lift itself, regardless of which facet index it uses. -/
theorem kuhnFaceLiftCell_unique_incident {d q : ℕ}
    (c : Cell (d + 1) q)
    (c' : Cell (d + 2) q) (m : Fin (d + 3))
    (heq : facetVerts (kuhnFaceLiftCell c) 0 = facetVerts c' m) :
    c' = kuhnFaceLiftCell c := by
  rcases facet0_eq_imp (kuhnFaceLiftCell c) c' m heq with heq' | ⟨hvalid, _⟩
  · exact heq'
  · exact False.elim (not_shiftValid_kuhnFaceLiftCell c hvalid)

end FairDivision.FE
