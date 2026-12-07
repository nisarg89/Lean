import Complexitylib.Tactic.PolyTime
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Evaluation of any fixed natural polynomial preserves actual unary FP. -/

set_option autoImplicit false

namespace Complexity

open Complexity.Tactic.PolyTime

/-- The polynomial is fixed syntax. The result is built from existing
machine-based addition, multiplication and fixed-power closure. -/
theorem UnaryFn.polynomial {n : List Bool → ℕ} (hn : UnaryFn n) (p : Polynomial ℕ) :
    UnaryFn (fun z => p.eval (n z)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial k a =>
      simpa only [Polynomial.eval_monomial] using (UnaryFn.const a).mul (hn.pow_const k)

end Complexity
