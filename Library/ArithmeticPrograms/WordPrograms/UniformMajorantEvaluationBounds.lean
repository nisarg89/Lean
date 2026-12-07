import Lax759944Proofs.RamToTM.Polytime
import Mathlib.Tactic

/-!
# Uniform cost of the existing polynomial-budget evaluator

The reverse RAM interpreter evaluates a coefficient-sum monomial in unary.
Its degree is a parameter in the syntax, so a fixed-degree asymptotic claim
alone cannot justify a family of growing programs. These inequalities bound
the literal evaluator recurrence in its coefficient, argument and degree.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformMajorantEvaluationBounds

open Lax759944Proofs.RamToTM Polynomial

/-- The actual unary evaluator performs only a geometric amount of work.
This bound includes degree zero and coefficient zero. -/
theorem unaryPowerCost_le (a b d : ℕ) :
    unaryPowerCost a b d ≤ 6 * (d+1) * (a+1) * (b+1) ^ (d+1) := by
  induction d generalizing a with
  | zero => simp [unaryPowerCost]
  | succ d ih =>
      have hRec := ih (a*b)
      have hBase : a*b+1 ≤ (a+1)*(b+1) := by nlinarith
      have hPower : b+1 ≤ (b+1)^(d+2) := by
        simpa using Nat.pow_le_pow_right (by omega : 0<b+1) (by omega : 1≤d+2)
      have hLocal : a*(2*b+3)+2+a*b+1 ≤ 6*(a+1)*(b+1)^(d+2) := by
        have := Nat.mul_le_mul_left (6*(a+1)) hPower
        nlinarith
      have hRec' : unaryPowerCost (a*b) b (d+1-1) ≤
          6*(d+1)*(a+1)*(b+1)^(d+2) := by
        simpa only [Nat.add_sub_cancel,show d+2=(d+1)+1 by omega,pow_succ,
          Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
          hRec.trans (Nat.mul_le_mul_right ((b+1)^(d+1))
            (Nat.mul_le_mul_left (6*(d+1)) hBase))
      simp only [unaryPowerCost]
      have hRec'' : unaryPowerCost (a*b) b d ≤
          6*(d+1)*(a+1)*(b+1)^(d+2) := by simpa using hRec'
      nlinarith

/-- Uniform ruler for the exact evaluator appearing in the upstream
interpreter time polynomial; its exponent is exposed explicitly. -/
theorem simpleMajorantEvalCost_le (p : Polynomial ℕ) (n : ℕ) :
    (simpleMajorantEvalCostPolynomial p).eval n ≤
      6*(p.natDegree+1)*(polyCoeffSum p+1)*(n+2)^(p.natDegree+1) := by
  rw [simpleMajorantEvalCostPolynomial_eval]
  simpa [Nat.add_assoc] using unaryPowerCost_le (polyCoeffSum p) (n+1) p.natDegree

/-- If the family has a uniform degree and coefficient bound, computing
its budget keeps those same parameters. No hidden degree is chosen per n. -/
theorem simpleMajorantEvalCost_le_of_caps (p : Polynomial ℕ) (n C d : ℕ)
    (hC : polyCoeffSum p ≤ C) (hd : p.natDegree ≤ d) :
    (simpleMajorantEvalCostPolynomial p).eval n ≤
      6*(d+1)*(C+1)*(n+2)^(d+1) := by
  apply (simpleMajorantEvalCost_le p n).trans
  gcongr

/-- A separate convenient ruler for the width itself. -/
theorem simulationWidth_le_of_caps (p : Polynomial ℕ) (input : List ℕ) (C d : ℕ)
    (hC : polyCoeffSum p ≤ C) (hd : p.natDegree ≤ d) :
    simulationWordWidth p input ≤ C*(Lax759944.BinaryWordEncoding.bitSize input+1)^d+1 := by
  simp only [simulationWordWidth,polynomialSimpleMajorant_eval]
  gcongr

end FairDivision.Optimization.UniformMajorantEvaluationBounds
