import ArithmeticPrograms.Rational.SparseRationalArithmeticCost
import CompPoly.Multivariate.Operations
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# List-based sparse polynomial arithmetic with exact pair counts

CompPoly proves the polynomial semantics of its `ExtTreeMap` operations but
has no machine-cost theorem for those maps. A simple term-list representation
is an alternative runtime implementation: addition concatenates lists and
multiplication emits one term per input pair, without canonicalizing duplicate
monomials. This module proves the mathematical polynomial semantics and exact
number of generated pairs. It is only the algebraic layer; list traversal,
monomial comparison, duplicate combination, and RAM encoding remain to be
charged.
-/

set_option autoImplicit false

noncomputable section

namespace FairDivision.FE

/-- A possibly duplicated sparse term. Duplicates are allowed and denote
ordinary coefficient addition. -/
abbrev SparseTerm (d : ℕ) := (Fin d →₀ ℕ) × ℚ

/-- Mathematical meaning of the executable term list. -/
def sparseTermListValue {d : ℕ} : List (SparseTerm d) → MvPolynomial (Fin d) ℚ
  | [] => 0
  | t :: rest => MvPolynomial.monomial t.1 t.2 + sparseTermListValue rest

/-- Appending term lists denotes polynomial addition. -/
theorem sparseTermListValue_append {d : ℕ}
    (xs ys : List (SparseTerm d)) :
    sparseTermListValue (xs ++ ys) =
      sparseTermListValue xs + sparseTermListValue ys := by
  induction xs with
  | nil => simp [sparseTermListValue]
  | cons t rest ih =>
      simp only [List.cons_append, sparseTermListValue, ih]
      ring

/-- One outer term multiplied by every inner term. -/
def sparseScaleTerms {d : ℕ} (t : SparseTerm d)
    (ys : List (SparseTerm d)) : List (SparseTerm d) :=
  ys.map (fun u => (t.1 + u.1, t.2 * u.2))

@[simp] theorem sparseScaleTerms_length {d : ℕ} (t : SparseTerm d)
    (ys : List (SparseTerm d)) :
    (sparseScaleTerms t ys).length = ys.length := by
  simp [sparseScaleTerms]

/-- The nested-loop inner pass agrees with monomial multiplication. -/
theorem sparseScaleTerms_value {d : ℕ} (t : SparseTerm d)
    (ys : List (SparseTerm d)) :
    sparseTermListValue (sparseScaleTerms t ys) =
      MvPolynomial.monomial t.1 t.2 * sparseTermListValue ys := by
  induction ys with
  | nil => simp [sparseScaleTerms, sparseTermListValue]
  | cons u rest ih =>
      change MvPolynomial.monomial (t.1 + u.1) (t.2 * u.2) +
        sparseTermListValue (sparseScaleTerms t rest) = _
      rw [ih, sparseTermListValue, mul_add, MvPolynomial.monomial_mul_monomial]

/-- Fully expanded sparse multiplication; it creates no hidden terms. -/
def sparseTermListMul {d : ℕ} :
    List (SparseTerm d) → List (SparseTerm d) → List (SparseTerm d)
  | [], _ => []
  | t :: rest, ys => sparseScaleTerms t ys ++ sparseTermListMul rest ys

/-- The expanded list denotes exactly the ring product. -/
theorem sparseTermListMul_value {d : ℕ}
    (xs ys : List (SparseTerm d)) :
    sparseTermListValue (sparseTermListMul xs ys) =
      sparseTermListValue xs * sparseTermListValue ys := by
  induction xs with
  | nil => simp [sparseTermListMul, sparseTermListValue]
  | cons t rest ih =>
      rw [sparseTermListMul, sparseTermListValue_append,
        sparseScaleTerms_value, ih]
      simp only [sparseTermListValue, add_mul]

/-- Exactly one output term and one coefficient multiplication per pair. -/
theorem sparseTermListMul_length {d : ℕ}
    (xs ys : List (SparseTerm d)) :
    (sparseTermListMul xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [sparseTermListMul]
  | cons t rest ih =>
      simp only [sparseTermListMul, List.length_append,
        sparseScaleTerms_length, List.length_cons, Nat.succ_mul, ih]
      omega

/-- One generated term's rational coefficient has additive bit height. -/
theorem sparseScaleTerm_coefficient_bits {d : ℕ}
    (t u : SparseTerm d) :
    sparseRatBits (t.2 * u.2) ≤
      sparseRatBits t.2 + sparseRatBits u.2 :=
  sparseRatMul_bits t.2 u.2

/-- When two term lists denote CompPoly polynomials, their expanded product
denotes precisely the CompPoly multiplication used by the FE determinant. -/
theorem sparseTermListMul_compPoly {d : ℕ}
    (xs ys : List (SparseTerm d))
    (p q : CPoly.CMvPolynomial d ℚ)
    (hp : sparseTermListValue xs = CPoly.fromCMvPolynomial p)
    (hq : sparseTermListValue ys = CPoly.fromCMvPolynomial q) :
    sparseTermListValue (sparseTermListMul xs ys) =
      CPoly.fromCMvPolynomial (p * q) := by
  rw [sparseTermListMul_value, hp, hq, CPoly.map_mul]

end FairDivision.FE
