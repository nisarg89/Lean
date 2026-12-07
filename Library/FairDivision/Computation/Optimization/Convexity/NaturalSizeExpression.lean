import Lax109476Proofs.RamDotProduct
import Lax109476Proofs.RationalSizeBounds
import Lax218471Proofs.PolynomialBounds
import Mathlib.Tactic

/-!
# Symbolic polynomial bounds for rational arithmetic resources

The rational library already proves bit-size bounds for multiplication,
addition, powers and dot-product accumulators. This finite syntax merely
composes those bounds for application-specific height formulas. A second
syntax records counted instruction expressions whose nonpolynomial
numerical operands occur only through their binary sizes. Neither
interpreter is a new arithmetic algorithm or a computation oracle.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.NaturalSizeExpression

open Lax109476Proofs.RationalSizeBounds
open Lax109476Proofs.RamDotProduct
open Polynomial

inductive Expression where
  | constant (value : ℕ)
  | dimension
  | height
  | add (left right : Expression)
  | mul (left right : Expression)
  | maximum (left right : Expression)
  | power (value : Expression) (exponent : Polynomial ℕ)
  | dotCap (height : Expression)

namespace Expression

instance (n : ℕ) : OfNat Expression n := ⟨.constant n⟩
instance : Add Expression := ⟨.add⟩
instance : Mul Expression := ⟨.mul⟩

def eval : Expression → ℕ → ℕ → ℕ
  | .constant c, _, _ => c
  | .dimension, n, _ => n
  | .height, _, H => H
  | .add a b, n, H => a.eval n H + b.eval n H
  | .mul a b, n, H => a.eval n H * b.eval n H
  | .maximum a b, n, H => max (a.eval n H) (b.eval n H)
  | .power a p, n, H => (a.eval n H) ^ p.eval n
  | .dotCap a, n, H => cap n (a.eval n H)

/-- Replace dimension by input length and source height by its known
linear bit-size budget. All operations reuse imported size inequalities. -/
noncomputable def width : Expression → Polynomial ℕ
  | .constant c => C (Nat.size c)
  | .dimension => X
  | .height => X + 4
  | .add a b => a.width + b.width + 1
  | .mul a b => a.width + b.width
  | .maximum a b => a.width + b.width + 1
  | .power a p => p * a.width + 1
  | .dotCap a => (X + 1) * (2 * a.width + 3) + 1

/-- A source expression has the displayed polynomial bit-size bound. -/
theorem size_bound (e : Expression) (n H L : ℕ)
    (hn : n ≤ L) (hH : Nat.size H ≤ L + 4) :
    Nat.size (e.eval n H) ≤ e.width.eval L := by
  induction e with
  | constant c => simp [eval, width]
  | dimension => simpa [eval, width] using (size_le_self n).trans hn
  | height => simpa [eval, width] using hH
  | add a b ha hb =>
      have h := size_add_le (a.eval n H) (b.eval n H)
      simpa only [eval, width, eval_add, eval_one] using
        h.trans (by omega)
  | mul a b ha hb =>
      have h := size_mul_le (a.eval n H) (b.eval n H)
      simpa only [eval, width, eval_add] using h.trans (by omega)
  | maximum a b ha hb =>
      have hMax : max (a.eval n H) (b.eval n H) ≤ a.eval n H + b.eval n H := by omega
      have h := (Nat.size_le_size hMax).trans (size_add_le _ _)
      simpa only [eval, width, eval_add, eval_one] using h.trans (by omega)
  | power a p ha =>
      have hp := Lax218471Proofs.PolynomialBounds.eval_mono p hn
      have h := size_pow_le (a.eval n H) (p.eval n)
      apply h.trans
      simp only [width, eval_add, eval_mul, eval_one]
      gcongr
  | dotCap a ha =>
      have h := cap_size n (a.eval n H)
      apply h.trans
      simp only [width, eval_add, eval_mul, eval_X, eval_one, eval_ofNat]
      gcongr

/-- Every expression below an aggregated resource expression fits its
polynomial-exponent RAM base. -/
theorem lt_pow_of_le (e aggregate : Expression) (n H L : ℕ)
    (hn : n ≤ L) (hH : Nat.size H ≤ L + 4)
    (h : e.eval n H ≤ aggregate.eval n H) :
    e.eval n H < 2 ^ aggregate.width.eval L := by
  exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide)
    ((Nat.size_le_size h).trans (aggregate.size_bound n H L hn hH)))

end Expression

/-- Only coordinate counts, fixed constants and sizes of rational
height expressions appear in physical instruction counts. -/
inductive CostExpression where
  | constant (value : ℕ)
  | dimension
  | add (left right : CostExpression)
  | mul (left right : CostExpression)
  | size (value : Expression)

namespace CostExpression

instance (n : ℕ) : OfNat CostExpression n := ⟨.constant n⟩
instance : Add CostExpression := ⟨.add⟩
instance : Mul CostExpression := ⟨.mul⟩

def eval : CostExpression → ℕ → ℕ → ℕ
  | .constant c, _, _ => c
  | .dimension, n, _ => n
  | .add a b, n, H => a.eval n H + b.eval n H
  | .mul a b, n, H => a.eval n H * b.eval n H
  | .size a, n, H => Nat.size (a.eval n H)

noncomputable def polynomial : CostExpression → Polynomial ℕ
  | .constant c => C c
  | .dimension => X
  | .add a b => a.polynomial + b.polynomial
  | .mul a b => a.polynomial * b.polynomial
  | .size a => a.width

/-- An exact counted instruction expression yields a literal polynomial
by substituting the already proved rational bit-size bounds. -/
theorem bound (e : CostExpression) (n H L : ℕ)
    (hn : n ≤ L) (hH : Nat.size H ≤ L + 4) :
    e.eval n H ≤ e.polynomial.eval L := by
  induction e with
  | constant c => simp [eval, polynomial]
  | dimension => simpa [eval, polynomial] using hn
  | add a b ha hb =>
      simpa only [eval, polynomial, eval_add] using Nat.add_le_add ha hb
  | mul a b ha hb =>
      simpa only [eval, polynomial, eval_mul] using Nat.mul_le_mul ha hb
  | size a => exact a.size_bound n H L hn hH

end CostExpression

end FairDivision.Optimization.NaturalSizeExpression
