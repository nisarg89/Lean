import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedCopiedIntegerWord
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

/-!
# A literal polynomial bound for fixed-gap copied FE instance words

For each fixed rational accuracy `ζ`, the interpolation length,
replication constants, and entry alphabet are constants. The number
of copied agents is a cubic polynomial in the source population `n`;
the replication count is a polynomial in that agent count. This file
records those polynomials explicitly and bounds the complete framed
binary valuation word, including every labeled physical item.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open Polynomial

/-- Exact polynomial for the number of agents in the fixed expanded
market. The interpolation term is written in polynomial form. -/
noncomputable def expandedFixedAgentPolynomial (ζ : ℚ) : Polynomial ℕ :=
  let d := expandedRationalDimension ζ
  let T := expandedRationalInterpolation ζ
  let Cc := expandedRationalCopyCoefficient ζ
  let I := C (2 * T - 1) * X
  let k := C d * (C Cc * (X + 1) ^ 2 + C (2 * T) + I + 2)
  2 * k * X + I

/-- Exact evaluation of the expanded agent-count polynomial. -/
theorem expandedFixedAgentPolynomial_eval (ζ : ℚ) (n : ℕ) :
    (expandedFixedAgentPolynomial ζ).eval n =
      expandedFixedAgentCount ζ n := by
  simp [expandedFixedAgentPolynomial,
    expandedFixedAgentCount, expandedAgentCount,
    expandedPolynomialCopyCount, interpolationCount]
  ring

/-- Exact polynomial for the physical copy factor `Q`. -/
noncomputable def expandedFixedReplicationPolynomial (ζ : ℚ) : Polynomial ℕ :=
  1 + C (expandedRationalReplicationE ζ) +
    C (expandedRationalReplicationD ζ) *
      (expandedFixedAgentPolynomial ζ) ^ 2

/-- Exact evaluation of the replication-count polynomial. -/
theorem expandedFixedReplicationPolynomial_eval (ζ : ℚ) (n : ℕ) :
    (expandedFixedReplicationPolynomial ζ).eval n =
      expandedFixedReplicationCount ζ n := by
  simp [expandedFixedReplicationPolynomial,
    expandedFixedReplicationCount, replicationCount,
    expandedFixedAgentPolynomial_eval]
  ring

/-- An explicit fixed-gap polynomial bounding the complete physical
copied-market word. -/
noncomputable def expandedFixedCopiedWordPolynomial (ζ : ℚ) : Polynomial ℕ :=
  let A := expandedFixedAgentPolynomial ζ
  let Q := expandedFixedReplicationPolynomial ζ
  let b := expandedIntegerEntryBudget
    (expandedRationalInterpolation ζ)
  2 * A + 2 * (A * Q) + 2 + A * (A * Q) * C b

/-- The word polynomial evaluates to a simple expression in the exact
agent and copy counts. -/
theorem expandedFixedCopiedWordPolynomial_eval
    (ζ : ℚ) (n : ℕ) :
    let A := expandedFixedAgentCount ζ n
    let Q := expandedFixedReplicationCount ζ n
    let b := expandedIntegerEntryBudget
      (expandedRationalInterpolation ζ)
    (expandedFixedCopiedWordPolynomial ζ).eval n =
      2 * A + 2 * (A * Q) + 2 + A * (A * Q) * b := by
  simp [expandedFixedCopiedWordPolynomial,
    expandedFixedAgentPolynomial_eval,
    expandedFixedReplicationPolynomial_eval]

/-- The full binary copied-goods market word has polynomial length in
`n` for each fixed target `ζ`. -/
theorem fixedExpandedCopiedGoodsWord_length_polynomial
    (ζ : ℚ) {n : ℕ} (u : Fin n → Fin n → ℚ) :
    (fixedExpandedCopiedGoodsWord ζ u).length ≤
      (expandedFixedCopiedWordPolynomial ζ).eval n := by
  let A := expandedFixedAgentCount ζ n
  let Q := expandedFixedReplicationCount ζ n
  let b := expandedIntegerEntryBudget
    (expandedRationalInterpolation ζ)
  have hA : Nat.size A ≤ A :=
    Nat.size_le.2 A.lt_two_pow_self
  have hAQ : Nat.size (A * Q) ≤ A * Q :=
    Nat.size_le.2 (A * Q).lt_two_pow_self
  have hword := fixedExpandedCopiedGoodsWord_length_le ζ u
  change (fixedExpandedCopiedGoodsWord ζ u).length ≤
    2 * Nat.size A + 2 * Nat.size (A * Q) + 2 +
      A * (A * Q) * b at hword
  rw [expandedFixedCopiedWordPolynomial_eval]
  change (fixedExpandedCopiedGoodsWord ζ u).length ≤
    2 * A + 2 * (A * Q) + 2 + A * (A * Q) * b
  omega

/-- The same polynomial bounds the complete copied-chores market word. -/
theorem fixedExpandedCopiedChoresWord_length_polynomial
    (ζ : ℚ) {n : ℕ} (u : Fin n → Fin n → ℚ) :
    (fixedExpandedCopiedChoresWord ζ u).length ≤
      (expandedFixedCopiedWordPolynomial ζ).eval n := by
  let A := expandedFixedAgentCount ζ n
  let Q := expandedFixedReplicationCount ζ n
  let b := expandedIntegerEntryBudget
    (expandedRationalInterpolation ζ)
  have hA : Nat.size A ≤ A :=
    Nat.size_le.2 A.lt_two_pow_self
  have hAQ : Nat.size (A * Q) ≤ A * Q :=
    Nat.size_le.2 (A * Q).lt_two_pow_self
  have hword := fixedExpandedCopiedChoresWord_length_le ζ u
  change (fixedExpandedCopiedChoresWord ζ u).length ≤
    2 * Nat.size A + 2 * Nat.size (A * Q) + 2 +
      A * (A * Q) * b at hword
  rw [expandedFixedCopiedWordPolynomial_eval]
  change (fixedExpandedCopiedChoresWord ζ u).length ≤
    2 * A + 2 * (A * Q) + 2 + A * (A * Q) * b
  omega

end FairDivision.FE.Hardness
