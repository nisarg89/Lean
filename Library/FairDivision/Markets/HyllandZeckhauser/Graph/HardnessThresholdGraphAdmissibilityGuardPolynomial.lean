import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphWordAdmissibilityGuardRAM
import Lax109476Proofs.RationalSizeBounds
import Mathlib.Tactic

/-!
# Uniform source-time bound for the total graph degree guard

The graph-word reader and admissibility checker scan a dense n-by-n
matrix only a fixed number of times. Its source cost is quadratic in
the graph dimension for either outcome of the promise check.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace GraphWordAdmissibilityGuardRAM

/-- Preprocess, restore, and degree-check cost. -/
theorem prepareAndCheckGraphCost_quadratic
    (n : ℕ) :
    GraphAdmissibilityReadyRAM.prepareAndCheckGraphCost n ≤
      250 * (n + 1) ^ 2 := by
  dsimp [GraphAdmissibilityReadyRAM.prepareAndCheckGraphCost]
  nlinarith

/-- Reading the public Boolean graph word and checking its promise is
uniformly quadratic in the number of vertices. -/
theorem readGraphWordAndCheckCost_quadratic
    (n : ℕ) :
    readGraphWordAndCheckCost n ≤
      300 * (n + 1) ^ 2 := by
  have hsize : Nat.size n ≤ n :=
    Lax109476Proofs.RationalSizeBounds.size_le_self n
  dsimp [readGraphWordAndCheckCost, GraphAdmissibilityReadyRAM.prepareAndCheckGraphCost]
  nlinarith only [hsize, Nat.zero_le n, Nat.zero_le (n * n)]

end GraphWordAdmissibilityGuardRAM
end FairDivision.FE.Hardness
