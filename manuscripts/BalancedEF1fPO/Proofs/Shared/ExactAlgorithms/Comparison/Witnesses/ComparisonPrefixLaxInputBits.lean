import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxProgram
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentParetoLaxInputBits
import ArithmeticPrograms.LinearProgramming.LaxProgramFlatDataHeight
import Lax109476Proofs.RecoveryArithmeticBounds
import ArithmeticPrograms.WordPrograms.BinarySizeBounds
import Lax109476Proofs.RationalSizeBounds
import Mathlib.Tactic

/-!
# Bit size of the exact comparison-face LP

The comparison query is a split-variable, boxed common-margin LP.  Its
matrix entries are zero, units, valuation entries, or differences of two
valuation entries.  The only additional datum is the supplied box radius.
The displayed height and serialization bounds refer to the exact published
Lax program used by `comparisonPrefixLaxWitness`.


-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476.LinearProgram
open Lax109476.RationalEncoding
open Lax759944.BinaryWordEncoding
open Lax109476Proofs.RationalArithmeticBounds

/-- Uniform cap for valuation entries and the input radius. -/
def comparisonLaxSourceHeight {n m : ℕ}
    (w : Fin n → Fin m → ℚ) (R : ℚ) : ℕ :=
  max (rationalParetoSourceHeight w) (max R.num.natAbs R.den)

/-- Difference of two source entries, enlarged to include units. -/
def comparisonLaxProgramHeight {n m : ℕ}
    (w : Fin n → Fin m → ℚ) (R : ℚ) : ℕ :=
  2 * (comparisonLaxSourceHeight w R + 1) ^ 2 + 3

theorem comparisonLax_source_height
    {n m : ℕ} (w : Fin n → Fin m → ℚ) (R : ℚ)
    (i : Fin n) (g : Fin m) :
    Height (w i g) (comparisonLaxSourceHeight w R) :=
  height_mono _ (rationalPareto_input_entry_height w i g)
    (le_max_left _ _)

theorem comparisonLax_radius_height
    {n m : ℕ} (w : Fin n → Fin m → ℚ) (R : ℚ) :
    Height R (comparisonLaxSourceHeight w R) := by
  exact ⟨(le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

private theorem comparisonLax_base_height
    {n m : ℕ} (w : Fin n → Fin m → ℚ) (R : ℚ) :
    Height 0 (comparisonLaxSourceHeight w R + 1) ∧
    Height 1 (comparisonLaxSourceHeight w R + 1) ∧
    Height (-1) (comparisonLaxSourceHeight w R + 1) := by
  have hOne : 1 ≤ comparisonLaxSourceHeight w R + 1 := by omega
  have h1 := height_nat 1 (comparisonLaxSourceHeight w R + 1)
    hOne hOne
  exact ⟨height_mono 0 height_zero hOne,
    h1, height_neg 1 _ h1⟩

/-- Every pairwise equation coefficient has quadratic height in the
common source cap. -/
theorem comparisonLax_equation_height
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n) (R : ℚ)
    (row : ComparisonEquationRow n m)
    (col : ComparisonEquationColumn n anchor) :
    Height (comparisonEquationMatrix w anchor row col)
      (comparisonLaxProgramHeight w R) := by
  let S := comparisonLaxSourceHeight w R + 1
  have hz : Height (0 : ℚ) S :=
    (comparisonLax_base_height w R).1
  have h1 : Height (1 : ℚ) S :=
    (comparisonLax_base_height w R).2.1
  have hsource (i : Fin n) (g : Fin m) :
      Height (w i g) S :=
    height_mono _ (comparisonLax_source_height w R i g) (by omega)
  have hif (i a : Fin n) (g : Fin m) :
      Height (if a = i then w i g else 0) S := by
    split_ifs <;> first | exact hsource i g | exact hz
  have hunit (i a : Fin n) :
      Height (if a = i then (1 : ℚ) else 0) S := by
    split_ifs <;> first | exact h1 | exact hz
  cases col with
  | inl a =>
      change Height
        ((if a = row.2.1.1 then w row.2.1.1 row.1 else 0) -
         (if a = row.2.1.2 then w row.2.1.2 row.1 else 0)) _
      exact height_mono _
        (height_sub _ _ S S
          (hif row.2.1.1 a row.1)
          (hif row.2.1.2 a row.1)) (by
            dsimp [S, comparisonLaxProgramHeight]
            nlinarith)
  | inr a =>
      change Height
        ((if a.1 = row.2.1.2 then (1 : ℚ) else 0) -
         (if a.1 = row.2.1.1 then (1 : ℚ) else 0)) _
      exact height_mono _
        (height_sub _ _ S S
          (hunit row.2.1.2 a.1)
          (hunit row.2.1.1 a.1)) (by
            dsimp [S, comparisonLaxProgramHeight]
            nlinarith)

/-- Both assigned and unassigned comparison rows fit the same cap. -/
theorem comparisonLax_partial_matrix_height
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n) (R : ℚ)
    (sign : ComparisonEquationRow n m → Option Ordering)
    (row : ComparisonMarginRow n m)
    (col : ComparisonMarginColumn n anchor) :
    Height (comparisonPartialMarginMatrix w anchor sign row col)
      (comparisonLaxProgramHeight w R) := by
  let H := comparisonLaxProgramHeight w R
  have h0 : Height (0 : ℚ) H :=
    height_mono _ height_zero (by dsimp [H, comparisonLaxProgramHeight]; omega)
  have h1 : Height (1 : ℚ) H :=
    height_nat 1 H (by dsimp [H, comparisonLaxProgramHeight]; omega)
      (by dsimp [H, comparisonLaxProgramHeight]; omega)
  have hn1 : Height (-1 : ℚ) H := height_neg _ _ h1
  have heq (r : ComparisonEquationRow n m)
      (c : ComparisonEquationColumn n anchor) :
      Height (comparisonEquationMatrix w anchor r c) H :=
    comparisonLax_equation_height w anchor R r c
  cases row with
  | inl base =>
      cases base with
      | inl i =>
          cases col with
          | inl c =>
              cases c with
              | inl a =>
                  simp only [comparisonPartialMarginMatrix,
                    comparisonMarginMatrix]
                  split_ifs <;> first | exact h1 | exact h0
              | inr a =>
                  simpa [comparisonPartialMarginMatrix,
                    comparisonMarginMatrix] using h0
          | inr u =>
              simpa [comparisonPartialMarginMatrix,
                comparisonMarginMatrix] using hn1
      | inr b =>
          cases b <;> cases col with
          | inl c =>
              cases c <;>
                simp [comparisonPartialMarginMatrix,
                  comparisonMarginMatrix] <;>
                first | exact h1 | exact hn1 | exact h0
          | inr u =>
              simpa [comparisonPartialMarginMatrix,
                comparisonMarginMatrix] using h0
  | inr eqflag =>
      rcases eqflag with ⟨r, flag⟩
      cases hs : sign r with
      | none =>
          simpa [comparisonPartialMarginMatrix, hs] using h0
      | some o =>
          cases flag <;> cases col with
          | inl c =>
              simp only [comparisonPartialMarginMatrix, hs,
                comparisonMarginMatrix]
              split_ifs <;> first
                | exact height_neg _ _ (heq r c)
                | exact heq r c
                | exact h0
          | inr u =>
              simp [comparisonPartialMarginMatrix, hs,
                comparisonMarginMatrix] <;> first
                | exact hn1
                | exact h0
                | split_ifs <;> first | exact hn1 | exact h0

/-- Height of every matrix/RHS/objective entry in the actual Lax query. -/
theorem comparisonPrefixLaxProgram_height
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n) (R : ℚ)
    (k : ℕ) (s : Fin k → Ordering) :
    let P := comparisonPrefixLaxProgram w anchor R k s
    let H := comparisonLaxProgramHeight w R
    (∀ i j, Height (P.A i j) H) ∧
      (∀ i, Height (P.b i) H) ∧
      (∀ j, Height (P.c j) H) := by
  dsimp
  let H := comparisonLaxProgramHeight w R
  have h0 : Height (0 : ℚ) H :=
    height_mono _ height_zero (by dsimp [H, comparisonLaxProgramHeight]; omega)
  have h1 : Height (1 : ℚ) H :=
    height_nat 1 H (by dsimp [H, comparisonLaxProgramHeight]; omega)
      (by dsimp [H, comparisonLaxProgramHeight]; omega)
  have hn1 : Height (-1 : ℚ) H := height_neg _ _ h1
  have hR : Height R H :=
    height_mono _ (comparisonLax_radius_height w R) (by
      dsimp [H, comparisonLaxProgramHeight]; nlinarith)
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    change Height
      (-comparisonLaxSplitMatrix w anchor
        (comparisonPrefixPartialSign k s)
        ((comparisonLaxRowCode n m anchor).symm i)
        ((comparisonLaxVarCode n anchor).symm j)) H
    apply height_neg
    cases (comparisonLaxRowCode n m anchor).symm i with
    | inl row =>
        cases (comparisonLaxVarCode n anchor).symm j with
        | inl col =>
            exact comparisonLax_partial_matrix_height w anchor R
              (comparisonPrefixPartialSign k s) row col
        | inr col =>
            exact height_neg _ _
              (comparisonLax_partial_matrix_height w anchor R
                (comparisonPrefixPartialSign k s) row col)
    | inr box =>
        rcases box with ⟨col, upper⟩
        cases upper <;>
        cases (comparisonLaxVarCode n anchor).symm j <;>
        simp [comparisonLaxSplitMatrix] <;>
        split_ifs <;> first | exact h1 | exact hn1 | exact h0
  · intro i
    change Height
      (-comparisonLaxSplitRhs anchor R
        ((comparisonLaxRowCode n m anchor).symm i)) H
    apply height_neg
    cases (comparisonLaxRowCode n m anchor).symm i with
    | inl row =>
        cases row with
        | inl base =>
            cases base with
            | inl _ => simpa [comparisonLaxSplitRhs,
                comparisonMarginRhs] using h0
            | inr flag =>
                cases flag with
                | false =>
                    simpa [comparisonLaxSplitRhs, comparisonMarginRhs] using h1
                | true =>
                    simpa [comparisonLaxSplitRhs, comparisonMarginRhs] using hn1
        | inr _ =>
            simpa [comparisonLaxSplitRhs,
              comparisonMarginRhs] using h0
    | inr box =>
        rcases box with ⟨col, upper⟩
        cases upper <;> cases col with
        | inl c =>
            cases c <;>
              simp [comparisonLaxSplitRhs,
                comparisonMarginLower,
                comparisonMarginUpper] <;>
              first | exact hR | exact height_neg _ _ hR
                    | exact h1 | exact hn1 | exact h0
        | inr u =>
            simp [comparisonLaxSplitRhs,
              comparisonMarginLower,
              comparisonMarginUpper] <;>
              first | exact h1 | exact hn1 | exact h0
  · intro j
    change Height
      (-comparisonLaxSplitMinCost
        ((comparisonLaxVarCode n anchor).symm j)) H
    cases (comparisonLaxVarCode n anchor).symm j <;>
      simp [comparisonLaxSplitMinCost] <;>
      split_ifs <;> first | exact h1 | exact hn1 | exact h0

/-- The row-major source array has the same height bound. -/
theorem comparisonPrefixLaxFlatData_height
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n) (R : ℚ)
    (k : ℕ) (s : Fin k → Ordering) :
    ∀ q ∈ FairDivision.Optimization.flatProgramData
      (comparisonPrefixLaxProgram w anchor R k s),
      Height q (comparisonLaxProgramHeight w R) := by
  obtain ⟨hA, hb, hc⟩ :=
    comparisonPrefixLaxProgram_height w anchor R k s
  exact FairDivision.Optimization.flatProgramData_height
    (comparisonPrefixLaxProgram w anchor R k s)
    (comparisonLaxProgramHeight w R) hA hb hc

/-- Exact encoded solver-input length bound, with no hidden query size. -/
theorem comparisonPrefixLaxProgram_bitSize_le
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n) (R : ℚ)
    (k : ℕ) (s : Fin k → Ordering) :
    let rows := Fintype.card (ComparisonLaxSplitRow n m anchor)
    let cols := Fintype.card (ComparisonLaxSplitVar n anchor)
    bitSize (encodeProgram
      (comparisonPrefixLaxProgram w anchor R k s)) ≤
      rows + cols + 2 + (rows * cols + rows + cols) *
        (4 + 2 * Nat.size (comparisonLaxProgramHeight w R)) := by
  obtain ⟨hA, hb, hc⟩ :=
    comparisonPrefixLaxProgram_height w anchor R k s
  exact Lax109476Proofs.RecoveryArithmeticBounds.program_height_size
    (comparisonPrefixLaxProgram w anchor R k s)
    (comparisonLaxProgramHeight w R) hA hb hc

open Lax109476Proofs.RationalSizeBounds

/-- Generic size arithmetic for the comparison LP height expression. -/
theorem comparisonLaxProgramHeight_size_le_of_source
    {n m C : ℕ} (w : Fin n → Fin m → ℚ) (R : ℚ)
    (hSource : comparisonLaxSourceHeight w R ≤ 2 ^ C) :
    Nat.size (comparisonLaxProgramHeight w R) ≤ 2 * C + 20 := by
  let S := comparisonLaxSourceHeight w R
  have hS : Nat.size S ≤ C + 1 := by
    have h := Nat.size_le_size hSource
    simpa [Nat.size_pow] using h
  have hS1 := natSize_succ_le S
  have hPow := size_pow_le (S + 1) 2
  have hMul := size_mul_le 2 ((S + 1) ^ 2)
  have hAdd := size_add_le (2 * (S + 1) ^ 2) 3
  have hTwo : Nat.size 2 = 2 := by decide
  have hThree : Nat.size 3 = 2 := by decide
  change Nat.size (2 * (S + 1) ^ 2 + 3) ≤ 2 * C + 20
  omega


end FairDivision.FE
