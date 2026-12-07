import CompPoly.Multivariate.PartialEval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Data.Rat.Denumerable

/-!
# Sparse first-coordinate specialization

CompPoly's `partialEvalFirst` is executable. This bridge identifies it with
Mathlib's `finSuccEquiv`/univariate-evaluation specialization, so the
existing degree and grid proofs can certify a later executable search.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Executable sparse specialization agrees with the mathematical
specialization used by the existing coordinatewise-grid proof. -/
theorem fromCMvPolynomial_partialEvalFirst {n : ℕ}
    (a : ℚ) (p : CPoly.CMvPolynomial (n + 1) ℚ) :
    CPoly.fromCMvPolynomial
      (CPoly.CMvPolynomial.partialEvalFirst a p) =
      Polynomial.eval (MvPolynomial.C a)
        (MvPolynomial.finSuccEquiv ℚ n (CPoly.fromCMvPolynomial p)) := by
  apply MvPolynomial.funext
  intro x
  calc
    MvPolynomial.eval x
        (CPoly.fromCMvPolynomial
          (CPoly.CMvPolynomial.partialEvalFirst a p)) =
        (CPoly.CMvPolynomial.partialEvalFirst a p).eval x :=
          (CPoly.eval_equiv (p := CPoly.CMvPolynomial.partialEvalFirst a p)
            (vals := x)).symm
    _ = p.eval (Fin.cons a x) :=
      CPoly.CMvPolynomial.partialEvalFirst_eval a p x
    _ = MvPolynomial.eval (Fin.cons a x)
          (CPoly.fromCMvPolynomial p) :=
      CPoly.eval_equiv (p := p) (vals := Fin.cons a x)
    _ = MvPolynomial.eval x
          (Polynomial.eval (MvPolynomial.C a)
            (MvPolynomial.finSuccEquiv ℚ n (CPoly.fromCMvPolynomial p))) := by
      have hcons : Fin.cons a x =
          Fin.cases (n := n) (motive := fun _ => ℚ) a x := rfl
      rw [hcons]
      simpa only [MvPolynomial.eval_C] using
        (MvPolynomial.eval_polynomial_eval_finSuccEquiv
          (x := x) (CPoly.fromCMvPolynomial p) (MvPolynomial.C a)).symm

end FairDivision.FE
