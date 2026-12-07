import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedFixedWordWidth
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedCopiedWordPolynomial
import Mathlib.Tactic

/-!
# A literal polynomial envelope for fixed-gap scalar guards

The only nonpolynomial-looking scalar terms are `Nat.size n` and the
universal-good quotient.  Replacing them by `n` and `k*n` gives a
sum of explicit polynomial expressions.  The remaining parser powers
are handled at the binary-width level in the preceding module.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A pointwise polynomial upper list for the arithmetic guard words. -/
def expandedFixedScalarPolynomialWords
    (ζ : ℚ) (n : ℕ) : List ℕ :=
  let d := expandedRationalDimension ζ
  let T := expandedRationalInterpolation ζ
  let Cc := expandedRationalCopyCoefficient ζ
  let E := expandedRationalReplicationE ζ
  let D := expandedRationalReplicationD ζ
  let k := expandedPolynomialCopyCount d T Cc n
  let A := expandedAgentCount n k T
  let Q := replicationCount A E D
  let M := A * Q
  let N := A * M
  [2, n, d, T, Cc, E, D,
    n + 1, (n + 1) * (n + 1),
    2 * T, 2 * T - 1, interpolationCount n T,
    Cc * (n + 1) ^ 2,
    Cc * (n + 1) ^ 2 + 2 * T +
      interpolationCount n T + 2,
    2 * k, 2 * k * n, A, A ^ 2, D * A ^ 2,
    1 + E, Q, n,
    2 * n + 1, 2 * (2 * n + 1),
    n * n, n * k, 2 * (n * k),
    k * n,
    n * k + k * n,
    M, N, 4 * T + 3, 8 * T + 3]

/-- The sum of polynomial guard words bounds the exact scalar list. -/
theorem expandedFixedScalar_sum_le_polynomialWords
    (ζ : ℚ) (n : ℕ) :
    (expandedFixedScalarGuardWords ζ n).sum ≤
      (expandedFixedScalarPolynomialWords ζ n).sum := by
  let d := expandedRationalDimension ζ
  let T := expandedRationalInterpolation ζ
  let Cc := expandedRationalCopyCoefficient ζ
  let k := expandedPolynomialCopyCount d T Cc n
  have hnsize : n.size ≤ n :=
    Nat.size_le.2 n.lt_two_pow_self
  have huniversal : universalGoodCount n k d ≤ k * n := by
    unfold universalGoodCount
    exact Nat.div_le_self _ _
  simp only [expandedFixedScalarGuardWords,
    expandedFixedScalarPolynomialWords,
    List.sum_cons, List.sum_nil]
  gcongr <;> first | exact hnsize | exact huniversal

/-- This numeric expression is polynomial in `n` for fixed `ζ`;
the next theorem gives its polynomial witness. -/
def expandedFixedScalarPolynomialValue
    (ζ : ℚ) (n : ℕ) : ℕ :=
  (expandedFixedScalarPolynomialWords ζ n).sum

/-- Replacing the scalar sum in the word-width bound by its literal
polynomial envelope. -/
theorem expandedFixedWordBound_size_polynomialValue
    {n : ℕ} (ζ : ℚ)
    (u : Fin n → Fin n → ℚ) :
    Nat.size (expandedFixedWordBound ζ u) ≤
      40 + 38 *
        (expandedFixedScalarPolynomialValue ζ n +
          (FairDivision.FE.rationalInstanceBits u).length +
          (FairDivision.FE.rationalTableBits u).length +
          n + 4) := by
  have hwidth := expandedFixedWordBound_size_le ζ u
  have hscalar :=
    expandedFixedScalar_sum_le_polynomialWords ζ n
  dsimp [expandedFixedGuardWidthCap,
    expandedFixedScalarPolynomialValue] at hwidth ⊢
  omega

end FairDivision.FE.Hardness

namespace FairDivision.FE.Hardness

open Polynomial

/-- Exact fixed-gap copy-count polynomial. -/
noncomputable def expandedFixedCopyPolynomial (ζ : ℚ) : Polynomial ℕ :=
  let d := expandedRationalDimension ζ
  let T := expandedRationalInterpolation ζ
  let Cc := expandedRationalCopyCoefficient ζ
  let I := X * C (2 * T - 1)
  C d * (C Cc * (X + 1) ^ 2 + C (2 * T) + I + 2)

theorem expandedFixedCopyPolynomial_eval
    (ζ : ℚ) (n : ℕ) :
    (expandedFixedCopyPolynomial ζ).eval n =
      expandedPolynomialCopyCount
        (expandedRationalDimension ζ)
        (expandedRationalInterpolation ζ)
        (expandedRationalCopyCoefficient ζ) n := by
  simp only [expandedFixedCopyPolynomial, expandedPolynomialCopyCount, interpolationCount,
    eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_one, eval_ofNat]

/-- The scalar envelope as one literal polynomial over naturals. -/
noncomputable def expandedFixedScalarEnvelopePolynomial
    (ζ : ℚ) : Polynomial ℕ :=
  let d := expandedRationalDimension ζ
  let T := expandedRationalInterpolation ζ
  let Cc := expandedRationalCopyCoefficient ζ
  let E := expandedRationalReplicationE ζ
  let D := expandedRationalReplicationD ζ
  let k := expandedFixedCopyPolynomial ζ
  let I := X * C (2 * T - 1)
  let A := expandedFixedAgentPolynomial ζ
  let Q := expandedFixedReplicationPolynomial ζ
  let M := A * Q
  let N := A * M
  ([2, X, C d, C T, C Cc, C E, C D,
    X + 1, (X + 1) * (X + 1),
    C (2 * T), C (2 * T - 1), I,
    C Cc * (X + 1) ^ 2,
    C Cc * (X + 1) ^ 2 + C (2 * T) + I + 2,
    2 * k, 2 * k * X, A, A ^ 2, C D * A ^ 2,
    1 + C E, Q, X,
    2 * X + 1, 2 * (2 * X + 1),
    X * X, X * k, 2 * (X * k),
    k * X,
    X * k + k * X,
    M, N, C (4 * T + 3), C (8 * T + 3)] :
      List (Polynomial ℕ)).sum

/-- Evaluation is exactly the numeric polynomial envelope. -/
theorem expandedFixedScalarEnvelopePolynomial_eval
    (ζ : ℚ) (n : ℕ) :
    (expandedFixedScalarEnvelopePolynomial ζ).eval n =
      expandedFixedScalarPolynomialValue ζ n := by
  simp only [expandedFixedScalarEnvelopePolynomial, expandedFixedScalarPolynomialValue,
    expandedFixedScalarPolynomialWords, List.sum_cons, List.sum_nil, eval_zero,
    eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat, eval_C,
    expandedFixedCopyPolynomial_eval, expandedFixedAgentPolynomial_eval,
    expandedFixedReplicationPolynomial_eval, interpolationCount]

end FairDivision.FE.Hardness
