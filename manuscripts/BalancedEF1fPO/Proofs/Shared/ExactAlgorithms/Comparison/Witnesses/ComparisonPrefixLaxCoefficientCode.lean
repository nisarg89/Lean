import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxQueryWriter
import ArithmeticPrograms.LinearProgramming.LaxFlatProgramDatum
import Mathlib.Tactic

/-!
# Seven-form coefficients of the comparison-face LP

Every entry in the actual Lax query is a literal, one signed valuation
cell, or one signed box radius.  The typed descriptor below is the
semantic target for the fixed RAM entry classifier.  No rational
addition is needed while writing an LP matrix cell.


-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The only rational entry forms used by a comparison-face LP. -/
inductive ComparisonLaxCoefficient (n m : ℕ) where
  | zero | one | negativeOne
  | valuation (i : Fin n) (g : Fin m)
  | negativeValuation (i : Fin n) (g : Fin m)
  | radius | negativeRadius
  deriving DecidableEq

namespace ComparisonLaxCoefficient

def value {n m : ℕ} (w : Fin n → Fin m → ℚ) (R : ℚ) :
    ComparisonLaxCoefficient n m → ℚ
  | .zero => 0
  | .one => 1
  | .negativeOne => -1
  | .valuation i g => w i g
  | .negativeValuation i g => -w i g
  | .radius => R
  | .negativeRadius => -R

def negate {n m : ℕ} :
    ComparisonLaxCoefficient n m → ComparisonLaxCoefficient n m
  | .zero => .zero
  | .one => .negativeOne
  | .negativeOne => .one
  | .valuation i g => .negativeValuation i g
  | .negativeValuation i g => .valuation i g
  | .radius => .negativeRadius
  | .negativeRadius => .radius

theorem value_negate {n m : ℕ}
    (w : Fin n → Fin m → ℚ) (R : ℚ)
    (c : ComparisonLaxCoefficient n m) :
    value w R (negate c) = -value w R c := by
  cases c <;> simp [value, negate]

end ComparisonLaxCoefficient

/-- One pairwise-equation coefficient, using the distinctness of the
pair to select at most one valuation entry. -/
def comparisonEquationCoefficientCode
    {n m : ℕ} (anchor : Fin n)
    (row : ComparisonEquationRow n m)
    (col : ComparisonEquationColumn n anchor) :
    ComparisonLaxCoefficient n m :=
  let g := row.1
  let i := row.2.1.1
  let j := row.2.1.2
  match col with
  | .inl a =>
      if a = i then .valuation i g
      else if a = j then .negativeValuation j g else .zero
  | .inr a =>
      if a.1 = j then .one
      else if a.1 = i then .negativeOne else .zero

/-- The small descriptor is exactly the manuscript's pairwise
comparison-matrix entry. -/
theorem comparisonEquationCoefficientCode_value
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n) (R : ℚ)
    (row : ComparisonEquationRow n m)
    (col : ComparisonEquationColumn n anchor) :
    (comparisonEquationCoefficientCode anchor row col).value w R =
      comparisonEquationMatrix w anchor row col := by
  have hij : row.2.1.1 ≠ row.2.1.2 :=
    ne_of_lt row.2.2
  cases col with
  | inl a =>
      by_cases hai : a = row.2.1.1
      · have haj : a ≠ row.2.1.2 := by
          intro heq
          exact hij (hai.symm.trans heq)
        simp [comparisonEquationCoefficientCode,
          ComparisonLaxCoefficient.value,
          comparisonEquationMatrix, hai, haj, hij, Ne.symm hij]
      · by_cases haj : a = row.2.1.2
        · simp [comparisonEquationCoefficientCode,
            ComparisonLaxCoefficient.value,
            comparisonEquationMatrix, hai, haj, hij, Ne.symm hij]
        · simp [comparisonEquationCoefficientCode,
            ComparisonLaxCoefficient.value,
            comparisonEquationMatrix, hai, haj, hij, Ne.symm hij]
  | inr a =>
      by_cases haj : a.1 = row.2.1.2
      · have hai : a.1 ≠ row.2.1.1 := by
          intro heq
          exact hij (heq.symm.trans haj)
        simp [comparisonEquationCoefficientCode,
          ComparisonLaxCoefficient.value,
          comparisonEquationMatrix, hai, haj, hij, Ne.symm hij]
      · by_cases hai : a.1 = row.2.1.1
        · simp [comparisonEquationCoefficientCode,
            ComparisonLaxCoefficient.value,
            comparisonEquationMatrix, hai, haj, hij, Ne.symm hij]
        · simp [comparisonEquationCoefficientCode,
            ComparisonLaxCoefficient.value,
            comparisonEquationMatrix, hai, haj, hij, Ne.symm hij]

/-- Descriptor for an original weak common-margin row. -/
def comparisonMarginCoefficientCode
    {n m : ℕ} (anchor : Fin n)
    (sign : ComparisonEquationRow n m → Ordering) :
    ComparisonMarginRow n m →
      ComparisonMarginColumn n anchor →
        ComparisonLaxCoefficient n m
  | .inl (.inl i), .inl (.inl j) =>
      if i = j then .one else .zero
  | .inl (.inl _), .inl (.inr _) => .zero
  | .inl (.inl _), .inr _ => .negativeOne
  | .inl (.inr false), .inl (.inl _) => .one
  | .inl (.inr true), .inl (.inl _) => .negativeOne
  | .inl (.inr _), .inl (.inr _) => .zero
  | .inl (.inr _), .inr _ => .zero
  | .inr (row, false), .inl col =>
      if sign row = .lt then
        (comparisonEquationCoefficientCode anchor row col).negate
      else comparisonEquationCoefficientCode anchor row col
  | .inr (row, true), .inl col =>
      if sign row = .eq then
        (comparisonEquationCoefficientCode anchor row col).negate
      else .zero
  | .inr (row, false), .inr _ =>
      if sign row = .eq then .zero else .negativeOne
  | .inr (_, true), .inr _ => .zero

theorem comparisonMarginCoefficientCode_value
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n) (R : ℚ)
    (sign : ComparisonEquationRow n m → Ordering)
    (row : ComparisonMarginRow n m)
    (col : ComparisonMarginColumn n anchor) :
    (comparisonMarginCoefficientCode anchor sign row col).value w R =
      comparisonMarginMatrix w anchor sign row col := by
  cases row with
  | inl base =>
      cases base with
      | inl i =>
          cases col with
          | inl c => cases c <;>
              simp [comparisonMarginCoefficientCode,
                comparisonMarginMatrix,
                ComparisonLaxCoefficient.value] <;>
              split_ifs <;> simp
          | inr u =>
              simp [comparisonMarginCoefficientCode,
                comparisonMarginMatrix,
                ComparisonLaxCoefficient.value]
      | inr flag =>
          cases flag <;> cases col with
          | inl c =>
              cases c <;>
                simp [comparisonMarginCoefficientCode,
                  comparisonMarginMatrix,
                  ComparisonLaxCoefficient.value]
          | inr u =>
              simp [comparisonMarginCoefficientCode,
                comparisonMarginMatrix,
                ComparisonLaxCoefficient.value]
  | inr pair =>
      rcases pair with ⟨r, flag⟩
      cases col with
      | inl c =>
          have hEntry := comparisonEquationCoefficientCode_value w anchor R r c
          have hNegative :
              (comparisonEquationCoefficientCode anchor r c).negate.value w R =
                -comparisonEquationMatrix w anchor r c :=
            (ComparisonLaxCoefficient.value_negate w R
              (comparisonEquationCoefficientCode anchor r c)).trans
              (congrArg (fun q : ℚ => -q) hEntry)
          -- Reduce only the row selector. Keep the interpretation function
          -- folded until its existing exact entry theorem has been used.
          cases hs : sign r <;> cases flag <;>
            simp only [comparisonMarginCoefficientCode,
              comparisonMarginMatrix, hs, reduceCtorEq, ite_true, ite_false]
          all_goals first | exact hEntry | exact hNegative | rfl
      | inr u =>
          cases hs : sign r <;> cases flag <;>
            simp only [comparisonMarginCoefficientCode,
              comparisonMarginMatrix, hs, reduceCtorEq, ite_true, ite_false,
              ComparisonLaxCoefficient.value]

/-- Unassigned comparison signs emit a zero coefficient. -/
def comparisonPartialCoefficientCode
    {n m : ℕ} (anchor : Fin n)
    (partialSign : ComparisonEquationRow n m → Option Ordering) :
    ComparisonMarginRow n m →
      ComparisonMarginColumn n anchor →
        ComparisonLaxCoefficient n m
  | .inl base, col =>
      comparisonMarginCoefficientCode anchor
        (fun _ => .eq) (.inl base) col
  | .inr (row, flag), col =>
      match partialSign row with
      | none => .zero
      | some sign =>
          comparisonMarginCoefficientCode anchor
            (fun _ => sign) (.inr (row, flag)) col

theorem comparisonPartialCoefficientCode_value
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n) (R : ℚ)
    (partialSign : ComparisonEquationRow n m → Option Ordering)
    (row : ComparisonMarginRow n m)
    (col : ComparisonMarginColumn n anchor) :
    (comparisonPartialCoefficientCode anchor partialSign row col).value
      w R = comparisonPartialMarginMatrix
        w anchor partialSign row col := by
  cases row with
  | inl base =>
      exact comparisonMarginCoefficientCode_value
        w anchor R (fun _ => .eq) (.inl base) col
  | inr pair =>
      rcases pair with ⟨r, flag⟩
      cases hs : partialSign r with
      | none =>
          simp [comparisonPartialCoefficientCode,
            comparisonPartialMarginMatrix, hs,
            ComparisonLaxCoefficient.value]
      | some sign =>
          simpa only [comparisonPartialCoefficientCode,
            comparisonPartialMarginMatrix, hs] using
            comparisonMarginCoefficientCode_value
              w anchor R (fun _ => sign) (.inr (r, flag)) col

/-- Descriptor of a split-variable matrix cell, including the final
negation made by the Lax adapter. -/
def comparisonLaxMatrixCoefficientCode
    {n m : ℕ} (anchor : Fin n)
    (partialSign : ComparisonEquationRow n m → Option Ordering) :
    ComparisonLaxSplitRow n m anchor →
      ComparisonLaxSplitVar n anchor →
        ComparisonLaxCoefficient n m
  | .inl row, .inl col =>
      (comparisonPartialCoefficientCode anchor partialSign row col).negate
  | .inl row, .inr col =>
      comparisonPartialCoefficientCode anchor partialSign row col
  | .inr (j, false), .inl col =>
      if j = col then .negativeOne else .zero
  | .inr (j, false), .inr col =>
      if j = col then .one else .zero
  | .inr (j, true), .inl col =>
      if j = col then .one else .zero
  | .inr (j, true), .inr col =>
      if j = col then .negativeOne else .zero

theorem comparisonLaxMatrixCoefficientCode_value
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n) (R : ℚ)
    (partialSign : ComparisonEquationRow n m → Option Ordering)
    (row : ComparisonLaxSplitRow n m anchor)
    (col : ComparisonLaxSplitVar n anchor) :
    (comparisonLaxMatrixCoefficientCode anchor partialSign
      row col).value w R =
        -comparisonLaxSplitMatrix w anchor partialSign row col := by
  cases row with
  | inl base =>
      cases col with
      | inl c =>
          simpa [comparisonLaxMatrixCoefficientCode,
            comparisonLaxSplitMatrix,
            ComparisonLaxCoefficient.value_negate] using
            (comparisonPartialCoefficientCode_value
              w anchor R partialSign base c)
      | inr c =>
          simpa [comparisonLaxMatrixCoefficientCode,
            comparisonLaxSplitMatrix] using
            (comparisonPartialCoefficientCode_value
              w anchor R partialSign base c)
  | inr box =>
      rcases box with ⟨j, upper⟩
      cases upper <;> cases col <;>
        simp [comparisonLaxMatrixCoefficientCode,
          comparisonLaxSplitMatrix,
          ComparisonLaxCoefficient.value] <;>
        split_ifs <;> simp

/-- RHS descriptor in the final, negated Lax program. -/
def comparisonLaxRhsCoefficientCode
    {n m : ℕ} (anchor : Fin n) :
    ComparisonLaxSplitRow n m anchor →
      ComparisonLaxCoefficient n m
  | .inl (.inl (.inr false)) => .negativeOne
  | .inl (.inl (.inr true)) => .one
  | .inl _ => .zero
  | .inr (.inl (.inl _), false) => .zero
  | .inr (.inl (.inl _), true) => .one
  | .inr (.inl (.inr _), _) => .radius
  | .inr (.inr _, false) => .zero
  | .inr (.inr _, true) => .one

/-- Cost descriptor in the final, negated Lax program. -/
def comparisonLaxCostCoefficientCode
    {n m : ℕ} {anchor : Fin n} :
    ComparisonLaxSplitVar n anchor → ComparisonLaxCoefficient n m
  | .inl (.inr _) => .one
  | .inr (.inr _) => .negativeOne
  | _ => .zero

/-- The remaining three-way flat index is a purely finite selector;
its physical implementation is a bounded row/column decoder. -/
def comparisonLaxFlatCoefficientCode
    {n m : ℕ} (anchor : Fin n)
    (k : ℕ) (s : Fin k → Ordering)
    (t : Fin (comparisonLaxEntryCount n m anchor)) :
    ComparisonLaxCoefficient n m :=
  let rows := comparisonLaxRows n m anchor
  let cols := comparisonLaxColumns n anchor
  if hA : t.val < rows * cols then
    comparisonLaxMatrixCoefficientCode anchor
      (comparisonPrefixPartialSign k s)
      ((comparisonLaxRowCode n m anchor).symm
        ((⟨t.val, hA⟩ : Fin (rows * cols)).divNat))
      ((comparisonLaxVarCode n anchor).symm
        ((⟨t.val, hA⟩ : Fin (rows * cols)).modNat))
  else if hb : t.val < rows * cols + rows then
    comparisonLaxRhsCoefficientCode anchor
      ((comparisonLaxRowCode n m anchor).symm
        ⟨t.val - rows * cols, by
          change t.val - rows * cols < rows
          omega⟩)
  else
    comparisonLaxCostCoefficientCode
      ((comparisonLaxVarCode n anchor).symm
        ⟨t.val - (rows * cols + rows), by
          have ht := t.isLt
          change t.val < rows * cols + rows + cols at ht
          change t.val - (rows * cols + rows) < cols
          omega⟩)

end FairDivision.FE
