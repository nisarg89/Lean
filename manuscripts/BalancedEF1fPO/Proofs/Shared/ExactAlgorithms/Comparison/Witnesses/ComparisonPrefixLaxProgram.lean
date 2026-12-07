import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.LaxFiniteLPAdapter
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxDirectIndex
import Mathlib.Tactic

/-!
# Exact Lax-form LP for a comparison-prefix face probe

This optional route asks the published rational LP solver to maximize
the common comparison margin. Free coordinates use nonnegative
positive and negative parts. Original weak rows and both sides of
the box are encoded explicitly. The row and column encoders are
computable finite-code orderings.

The pure program and its semantic row and objective bridges are
 Solver-reply decoding and
a costed FE matrix writer remain separate.
-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476.LinearProgram

/-- Recover a free rational comparison coordinate from two
nonnegative Lax variables. -/
def comparisonLaxSplitPoint {n : ℕ} {anchor : Fin n}
    (z : ComparisonLaxSplitVar n anchor → ℚ)
    (j : ComparisonMarginColumn n anchor) : ℚ :=
  z (.inl j) - z (.inr j)

/-- Lower-bound matrix. False is a lower box row; true is upper. -/
def comparisonLaxSplitMatrix {n m : ℕ}
    (w : Fin n → Fin m → ℚ) (anchor : Fin n)
    (partialSign : ComparisonEquationRow n m → Option Ordering) :
    ComparisonLaxSplitRow n m anchor →
      ComparisonLaxSplitVar n anchor → ℚ
  | .inl row, .inl j =>
      comparisonPartialMarginMatrix w anchor partialSign row j
  | .inl row, .inr j =>
      -comparisonPartialMarginMatrix w anchor partialSign row j
  | .inr (j, false), .inl l => if j = l then 1 else 0
  | .inr (j, false), .inr l => if j = l then -1 else 0
  | .inr (j, true), .inl l => if j = l then -1 else 0
  | .inr (j, true), .inr l => if j = l then 1 else 0

def comparisonLaxSplitRhs {n m : ℕ}
    (anchor : Fin n) (R : ℚ) :
    ComparisonLaxSplitRow n m anchor → ℚ
  | .inl row => comparisonMarginRhs row
  | .inr (j, false) => comparisonMarginLower anchor R j
  | .inr (j, true) => -comparisonMarginUpper anchor R j

/-- Minimizing this cost is maximizing the common margin. -/
def comparisonLaxSplitMinCost {n : ℕ} {anchor : Fin n} :
    ComparisonLaxSplitVar n anchor → ℚ
  | .inl j => if j = .inr () then -1 else 0
  | .inr j => if j = .inr () then 1 else 0

/-- Deterministic, computable natural-code row and variable indices. -/
def comparisonLaxRowCode (n m : ℕ) (anchor : Fin n) :
    ComparisonLaxSplitRow n m anchor ≃
      Fin (Fintype.card (ComparisonLaxSplitRow n m anchor)) :=
  comparisonSplitRowDirectCode n m anchor

def comparisonLaxVarCode (n : ℕ) (anchor : Fin n) :
    ComparisonLaxSplitVar n anchor ≃
      Fin (Fintype.card (ComparisonLaxSplitVar n anchor)) :=
  comparisonSplitVarDirectCode n anchor

/-- Comparison-margin query in the pinned solver's format. -/
def comparisonPrefixLaxProgram {n m : ℕ}
    (w : Fin n → Fin m → ℚ) (anchor : Fin n) (R : ℚ)
    (k : ℕ) (s : Fin k → Ordering) :
    Program ℚ
      (Fintype.card (ComparisonLaxSplitRow n m anchor))
      (Fintype.card (ComparisonLaxSplitVar n anchor)) :=
  LaxFiniteLP.toLaxProgram
    (comparisonLaxRowCode n m anchor)
    (comparisonLaxVarCode n anchor)
    (comparisonLaxSplitMatrix w anchor
      (comparisonPrefixPartialSign k s))
    (comparisonLaxSplitRhs anchor R)
    comparisonLaxSplitMinCost

/-- Original weak rows evaluate at the recovered free point. -/
theorem comparisonLaxSplitRow_original
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n)
    (partialSign : ComparisonEquationRow n m → Option Ordering)
    (z : ComparisonLaxSplitVar n anchor → ℚ)
    (row : ComparisonMarginRow n m) :
    (∑ j : ComparisonLaxSplitVar n anchor,
      comparisonLaxSplitMatrix w anchor
        partialSign (.inl row) j * z j) =
      ∑ j : ComparisonMarginColumn n anchor,
        comparisonPartialMarginMatrix w anchor
          partialSign row j * comparisonLaxSplitPoint z j := by
  simp [comparisonLaxSplitMatrix, comparisonLaxSplitPoint,
    Fintype.sum_sum_type, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, mul_sub, neg_mul]
  ring

/-- Lower and upper box rows concern exactly one free coordinate. -/
theorem comparisonLaxSplitRow_lower
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n)
    (partialSign : ComparisonEquationRow n m → Option Ordering)
    (z : ComparisonLaxSplitVar n anchor → ℚ)
    (j : ComparisonMarginColumn n anchor) :
    (∑ t : ComparisonLaxSplitVar n anchor,
      comparisonLaxSplitMatrix w anchor
        partialSign (.inr (j, false)) t * z t) =
          comparisonLaxSplitPoint z j := by
  simp [comparisonLaxSplitMatrix, comparisonLaxSplitPoint,
    Fintype.sum_sum_type, ite_mul, Finset.sum_ite_eq']
  ring

theorem comparisonLaxSplitRow_upper
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n)
    (partialSign : ComparisonEquationRow n m → Option Ordering)
    (z : ComparisonLaxSplitVar n anchor → ℚ)
    (j : ComparisonMarginColumn n anchor) :
    (∑ t : ComparisonLaxSplitVar n anchor,
      comparisonLaxSplitMatrix w anchor
        partialSign (.inr (j, true)) t * z t) =
          -comparisonLaxSplitPoint z j := by
  simp [comparisonLaxSplitMatrix, comparisonLaxSplitPoint,
    Fintype.sum_sum_type, ite_mul, Finset.sum_ite_eq']
  ring

/-- Lax feasibility is precisely the boxed weak system on the
decoded free point. -/
theorem comparisonPrefixLax_feasible_iff
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n) (R : ℚ)
    (k : ℕ) (s : Fin k → Ordering)
    (z : ComparisonLaxSplitVar n anchor → ℚ) :
    PrimalFeasible (comparisonPrefixLaxProgram
      w anchor R k s)
      (LaxFiniteLP.toFin
        (comparisonLaxVarCode n anchor) z) ↔
      (∀ t, 0 ≤ z t) ∧
      (∀ row : ComparisonMarginRow n m,
        comparisonMarginRhs row ≤
          ∑ j : ComparisonMarginColumn n anchor,
            comparisonPartialMarginMatrix w anchor
              (comparisonPrefixPartialSign k s) row j *
                comparisonLaxSplitPoint z j) ∧
      (∀ j : ComparisonMarginColumn n anchor,
        comparisonMarginLower anchor R j ≤
          comparisonLaxSplitPoint z j ∧
        comparisonLaxSplitPoint z j ≤
          comparisonMarginUpper anchor R j) := by
  classical
  rw [comparisonPrefixLaxProgram, LaxFiniteLP.feasible_iff]
  constructor
  · rintro ⟨hnonneg, hrows⟩
    refine ⟨hnonneg, ?_, ?_⟩
    · intro row
      simpa only [comparisonLaxSplitRhs,
        comparisonLaxSplitRow_original] using hrows (.inl row)
    · intro j
      constructor
      · simpa only [comparisonLaxSplitRhs,
          comparisonLaxSplitRow_lower] using
          hrows (.inr (j, false))
      · have hi := hrows (.inr (j, true))
        rw [comparisonLaxSplitRow_upper] at hi
        dsimp [comparisonLaxSplitRhs] at hi
        linarith
  · rintro ⟨hnonneg, hrows, hbox⟩
    refine ⟨hnonneg, ?_⟩
    intro row
    cases row with
    | inl original =>
        simpa only [comparisonLaxSplitRhs,
          comparisonLaxSplitRow_original] using
          hrows original
    | inr box =>
        rcases box with ⟨j, upper⟩
        cases upper with
        | false =>
            simpa only [comparisonLaxSplitRhs,
              comparisonLaxSplitRow_lower] using
              (hbox j).1
        | true =>
            rw [comparisonLaxSplitRow_upper]
            dsimp [comparisonLaxSplitRhs]
            linarith [(hbox j).2]

/-- The exact Lax objective is the common margin of the decoded
rational comparison point. -/
theorem comparisonPrefixLax_primalValue_eq_margin
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n) (R : ℚ)
    (k : ℕ) (s : Fin k → Ordering)
    (z : ComparisonLaxSplitVar n anchor → ℚ) :
    primalValue (comparisonPrefixLaxProgram w anchor R k s)
      (LaxFiniteLP.toFin
        (comparisonLaxVarCode n anchor) z) =
          comparisonLaxSplitPoint z (.inr ()) := by
  rw [comparisonPrefixLaxProgram,
    LaxFiniteLP.primalValue_toLaxProgram]
  simp [LaxFiniteLP.minValue,
    comparisonLaxSplitMinCost,
    comparisonLaxSplitPoint, Fintype.sum_sum_type,
    Finset.sum_ite_eq']
  ring

end FairDivision.FE
