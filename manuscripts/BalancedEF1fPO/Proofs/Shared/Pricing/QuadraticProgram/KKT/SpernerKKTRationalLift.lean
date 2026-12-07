import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerKKTLinearSystem

/-!
# Rational lift of a real active-set KKT solution

For a fixed active set, all KKT equations and inequalities are weak
rational linear rows. The compiled rational-real feasibility theorem,
reindexed to the tagged primal/multiplier variables, gives a rational
solution of exactly the same row system. This is a mathematical
existence theorem; a polynomial-time active-set algorithm and bit-size
bound are separate obligations.

This module and the focused rational KKT necessity audit compile with only standard Lean axioms.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A real solution to the exact rational active-set KKT row system has
a rational solution. -/
theorem finiteKKTWeakSystem_rational_of_real
    {V R : Type*} [Fintype V] [Fintype R]
    [DecidableEq V] [DecidableEq R]
    (Q c : V → ℚ) (A : R → V → ℚ) (b : R → ℚ)
    (active : Finset R)
    (hreal : ∃ z : FiniteKKTColumn V R active → ℝ,
      ∀ row : FiniteKKTRow V R active,
        ((finiteKKTRhs c b active row : ℚ) : ℝ) ≤
          ∑ col : FiniteKKTColumn V R active,
            ((finiteKKTMatrix Q A active row col : ℚ) : ℝ) * z col) :
    ∃ z : FiniteKKTColumn V R active → ℚ,
      ∀ row : FiniteKKTRow V R active,
        finiteKKTRhs c b active row ≤
          ∑ col : FiniteKKTColumn V R active,
            finiteKKTMatrix Q A active row col * z col := by
  exact rational_feasible_finite_vars_of_real
    (finiteKKTMatrix Q A active) (finiteKKTRhs c b active) hreal

end FairDivision.FE
