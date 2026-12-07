import FairDivision.Computation.Optimization.Duality.DualObjectiveConvex

/-!
# Unique boxed regularized dual optimum

The boxed feasible region is convex and the regularized objective has a
strict midpoint inequality. Hence its minimizer, when it exists, is unique.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- The regularized dual has at most one boxed minimizer. -/
theorem regularizedDual_argmax_subsingleton {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α : Fin n → ℝ)
    (M lam : ℝ) (hlam : 0 < lam) :
    (Econlib.Optimization.argmax
      (fun z : DualPoint n m => -regularizedDualObjective lam z)
      (dualFeasibleBox v α M)).Subsingleton := by
  intro x hx y hy
  by_contra hxy
  have hmid : dualMidpoint x y ∈ dualFeasibleBox v α M := by
    exact dualFeasibleBox_convex v α M hx.1 hy.1
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hxle : regularizedDualObjective lam x ≤
      regularizedDualObjective lam (dualMidpoint x y) := by
    have h := hx.2 hmid
    change -regularizedDualObjective lam (dualMidpoint x y) ≤
      -regularizedDualObjective lam x at h
    linarith
  have hyle : regularizedDualObjective lam y ≤
      regularizedDualObjective lam (dualMidpoint x y) := by
    have h := hy.2 hmid
    change -regularizedDualObjective lam (dualMidpoint x y) ≤
      -regularizedDualObjective lam y at h
    linarith
  have hstrict := regularizedDualObjective_midpoint_lt lam hlam x y hxy
  linarith

end FairDivision.Optimization
