import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceLiftDoor

/-!
# The initial one-dimensional Kuhn cell

For a positive grid scale, the unique cell touching the color-zero corner
of the one-simplex supplies the initial boundary door. This module is the
zero-dimensional base case for routing between nested faces.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN SpernerND

private def kuhnOneSourceBase (q : ℕ) : Fin 2 → ℕ :=
  fun i => if i = 0 then q - 1 else 1

/-- The one-dimensional cell adjacent to the corner opposite color one. -/
def kuhnOneSourceCell (q : ℕ) (hq : 0 < q) : Cell 1 q where
  base := kuhnOneSourceBase q
  perm := 1
  sum_base := by
    simp [kuhnOneSourceBase, Fin.sum_univ_succ]
    omega
  valid := by
    intro k i
    fin_cases k <;> fin_cases i <;>
      simp [kuhnOneSourceBase, voff, root] <;> omega

/-- The source cell's second vertex is the corner carrying color zero. -/
theorem kuhnOneSourceCell_vertex_last (q : ℕ) (hq : 0 < q) :
    (kuhnOneSourceCell q hq).vertex (Fin.last 1) = corner 1 q 0 := by
  apply Pt.ext
  funext i
  fin_cases i <;>
    simp [Cell.vertex, kuhnOneSourceCell, kuhnOneSourceBase, voff, root, corner] <;>
    omega

end FairDivision.FE
