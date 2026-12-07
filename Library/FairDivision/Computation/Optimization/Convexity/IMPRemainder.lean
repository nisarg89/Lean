import Lax808846Proofs.Bounds
import Mathlib.Tactic

/-!
# Remainder in the upstream finite IMP instruction set

The upstream language has division and truncated subtraction, and does not
have a remainder opcode. This local abbreviation uses precisely those
existing constructors. Its repeated operand evaluations are included in
Expr.size, and its intermediate quotient/product never exceeds the dividend.
-/

set_option autoImplicit false

namespace Lax808846Proofs.Imp

abbrev Expr.remainder (e d : Expr) : Expr := .sub e (.mul (.div e d) d)

theorem Expr.size_remainder (e d : Expr) :
    (e.remainder d).size = 2 * e.size + 2 * d.size + 3 := by
  simp [Expr.remainder, Expr.size]
  omega

theorem Expr.remainder_eval (e d : Expr) (σ : Env) (m n : ℕ)
    (he : e.eval σ = some m) (hd : d.eval σ = some n) :
    (e.remainder d).eval σ = some (m % n) := by
  simp [Expr.remainder, Expr.eval, he, hd, Bop.apply_sub, Bop.apply_mul,
    Bop.apply_div, ← Nat.mod_eq_sub_div_mul]

theorem Expr.remainder_evalB (B : ℕ) (e d : Expr) (σ : Env) (m n : ℕ)
    (he : e.evalB B σ = some m) (hd : d.evalB B σ = some n) :
    (e.remainder d).evalB B σ = some (m % n) := by
  have hm : m < B := Expr.lt_of_evalB he
  have hq : m / n < B := (Nat.div_le_self m n).trans_lt hm
  have hp : m / n * n < B := (Nat.div_mul_le_self m n).trans_lt hm
  have hr : m % n < B := (Nat.mod_le m n).trans_lt hm
  simp [Expr.remainder, Expr.evalB, he, hd, Bop.apply_sub, Bop.apply_mul,
    Bop.apply_div, fit_self hq, fit_self hp, ← Nat.mod_eq_sub_div_mul, fit_self hr]

end Lax808846Proofs.Imp
