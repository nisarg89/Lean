import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentProductScaleFEPolynomial
import Mathlib.Tactic

/-!
# Explicit polynomial instruction count of the FE ordinary preprocessor

The product fold, rational scaling, value scan, eta factorial/power
loops, and grouped output writer contribute the displayed cost. The
numeric height parameter is a power of two, so its `Nat.size` is
linear in the original table's entrywise bit size.

-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The exact summed cost appearing in the full source Spec. -/
def fixedAgentFullPreprocessorCost (n m L : ℕ) : ℕ :=
  ((36 * (n * m) + 32) + 2 +
    ((13 * (n * m) + 8) + 2 +
      ((72 * (fixedAgentProductScaleM L).size + 135) *
        (n * m) + 26))) +
    (16 * (n * m) + 10) +
    (24 * (n + 1) + 206) +
    (33 * (n * m) + 45)

/-- This instruction count is a single quadratic expression in the
number of entries and their total input bit length, plus a linear
fixed-agent term. -/
theorem fixedAgentFullPreprocessorCost_polynomial
    (n m L : ℕ) :
    fixedAgentFullPreprocessorCost n m L =
      (72 * L + 449) * (n * m) + 24 * n + 355 := by
  have hSize : (fixedAgentProductScaleM L).size = L + 3 := by
    dsimp [fixedAgentProductScaleM]
    rw [Nat.size_pow]
  simp [fixedAgentFullPreprocessorCost, hSize]
  ring

end FairDivision.FE
