import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerGridCRNTBridge
import BalancedEF1fPO.Proofs.Shared.Verification.Sperner.SpernerNGeometric
import Mathlib.Tactic

/-!
# Exact rational mesh bound for FE's computational KKM grid

CRNT's integer simple-root geometry proves that two vertices of a Kuhn cell
differ by at most one in each barycentric coordinate. This bridge states the
result directly for FE's rational weights, with the denominator stored in
binary. It is a strengthening of the manuscript's `2n/q` estimate for the
same triangulation, with no change to the chosen grid.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- Every pair of Kuhn-cell vertices is at most `1/q` apart in each exact
rational barycentric coordinate. -/
theorem kuhnCell_rational_coord_mesh
    {d q : ℕ} (hq : 0 < q) (c : Cell d q)
    (k k' i : Fin (d + 1)) :
    |(kuhnCellFEVertex c k).toWeight i -
      (kuhnCellFEVertex c k').toWeight i| ≤ 1 / (q : ℚ) := by
  have hcoordZ := vertex_coord_diff_le c k k' i
  have hcoordQ :
      |((c.vertex k).1 i : ℚ) - ((c.vertex k').1 i : ℚ)| ≤ 1 := by
    rw [abs_le] at hcoordZ ⊢
    constructor
    · exact_mod_cast hcoordZ.1
    · exact_mod_cast hcoordZ.2
  have hqrat : (0 : ℚ) < q := by exact_mod_cast hq
  change |((c.vertex k).1 i : ℚ) / (q : ℚ) -
    ((c.vertex k').1 i : ℚ) / (q : ℚ)| ≤ 1 / (q : ℚ)
  rw [← sub_div, abs_div, abs_of_pos hqrat]
  exact (div_le_div_iff_of_pos_right hqrat).mpr hcoordQ

end FairDivision.FE
