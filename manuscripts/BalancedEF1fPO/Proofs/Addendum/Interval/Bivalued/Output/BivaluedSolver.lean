import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Output.BivaluedOptimalityTransfer

/-! The executable ordinary solution for rational personalized bivalued valuations. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.Interval.BivaluedSolver

variable {n m : ℕ}

def intercept (v : Fin n → Fin m → ℚ) (i : Fin n) : ℚ :=
  BivaluedSolution.rowLow v i / BivaluedSolution.gap v i

def solve (hn : 0 < n) (v : Fin n → Fin m → ℚ) : Allocation n m :=
  BivaluedAssignmentTable.allocation hn (BivaluedSolution.highItems v)
    (BivaluedCostCompression.compress (intercept v) (n+m+2)) (BivaluedCostCompression.bound n (n+m+2)) (n+1)

theorem solve_spec (hn : 0 < n) (v : Fin n → Fin m → ℚ)
    (hv : ∀ i, ∃ a b : ℚ, ∀ g, v i g = a ∨ v i g = b) :
    IntegralSolution ((m/n : ℕ) : ℤ) (upperSize n m : ℤ) (toReal v) (solve hn v) := by
  apply BivaluedSolution.integralSolution_of_optimal hn v hv
  simpa only [solve, intercept, Rat.cast_div] using
    BivaluedOptimalityTransfer.allocation_optimal hn (BivaluedSolution.highItems v) (intercept v)

end FairDivision.FE.MixedManna.Interval.BivaluedSolver
