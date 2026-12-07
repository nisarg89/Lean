import Mathlib.Algebra.Polynomial.Eval.Defs

namespace Lax218471Proofs.PolynomialBounds

/-- Natural-coefficient polynomial bounds are monotone on natural inputs. -/
theorem eval_mono (p : Polynomial ℕ) {n m : ℕ} (h : n ≤ m) : p.eval n ≤ p.eval m := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using Nat.add_le_add hp hq
  | monomial d c =>
      simpa only [Polynomial.eval_monomial] using Nat.mul_le_mul_left c (Nat.pow_le_pow_left h d)

end Lax218471Proofs.PolynomialBounds
