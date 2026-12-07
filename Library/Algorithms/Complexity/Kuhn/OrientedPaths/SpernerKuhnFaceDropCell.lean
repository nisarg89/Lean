import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceDropBase
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceLiftOffset

/-!
# A valid lower Kuhn cell under every higher boundary zero facet

Restrict the first retained upper vertex to old coordinates and remove the
first root from the upper permutation. The upper remaining vertices certify
all validity inequalities of the resulting lower cell.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- Extract the lower cell from a higher cell whose zero facet lies on the
face opposite the final color. -/
noncomputable def kuhnFaceDropCell {d q : ℕ}
    (c : Cell (d + 2) q)
    (hface : ∀ v ∈ facetVerts c 0, v.1 (Fin.last (d + 2)) = 0) :
    Cell (d + 1) q where
  base := kuhnFaceDropBase c
  perm := kuhnFaceDropPerm c
  sum_base := kuhnFaceDropBase_sum c hface
  valid := by
    intro k i
    have hperm := kuhnFaceLiftPerm_drop c
      (kuhnBoundaryZeroFacet_first_root_last c hface)
    have hupper := c.vertex_val k.succ i.castSucc
    have hstart := c.vertex_val (1 : Fin (d + 3)) i.castSucc
    rw [← hperm, kuhnFaceLiftOffset_castSucc] at hupper
    rw [← hperm, voff_one, kuhnFaceLiftPerm_zero] at hstart
    change 0 ≤ ((c.vertex 1).1 i.castSucc : ℤ) +
      voff (kuhnFaceDropPerm c) k i
    omega

end FairDivision.FE
