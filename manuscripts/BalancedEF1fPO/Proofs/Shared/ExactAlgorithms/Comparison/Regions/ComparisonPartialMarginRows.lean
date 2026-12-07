import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ComparisonCommonMarginRows

/-!
# Strict-margin LP for a prefix of FE comparison signs

The manuscript enumerates arrangement faces by extending feasible sign
prefixes. An unassigned comparison contributes two vacuous zero rows to the
common-margin LP. This keeps the row type fixed while allowing the same
exact boxed feasibility engine to test each prefix directly.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Coefficients of the common-margin LP with optional comparison signs.
Unassigned comparison rows are identically zero. -/
def comparisonPartialMarginMatrix {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (anchor : Fin n)
    (partialSign : ComparisonEquationRow n m → Option Ordering) :
    ComparisonMarginRow n m → ComparisonMarginColumn n anchor → ℚ
  | .inl row, col =>
      comparisonMarginMatrix v anchor (fun _ => .eq) (.inl row) col
  | .inr (row, flag), col =>
      match partialSign row with
      | none => 0
      | some sign =>
          comparisonMarginMatrix v anchor (fun _ => sign) (.inr (row, flag)) col

/-- Execute the exact boxed positive-margin search on a sign prefix. -/
def comparisonPartialMarginSearch {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (anchor : Fin n)
    (R : ℚ) (partialSign : ComparisonEquationRow n m → Option Ordering) :
    Option (ComparisonMarginColumn n anchor → ℚ) := by
  letI : LinearOrder (ComparisonMarginRow n m) :=
    finiteEncodingLinearOrder _
  letI : LinearOrder (ComparisonMarginColumn n anchor) :=
    finiteEncodingLinearOrder _
  exact boxedFinitePositiveMarginSearch
    (comparisonPartialMarginMatrix v anchor partialSign)
    comparisonMarginRhs
    (comparisonMarginLower anchor R)
    (comparisonMarginUpper anchor R)
    (Sum.inr ())

/-- Weight and normalization rows are independent of the assigned signs. -/
theorem comparisonPartialMarginMatrix_base {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (anchor : Fin n)
    (partialSign : ComparisonEquationRow n m → Option Ordering)
    (fullSign : ComparisonEquationRow n m → Ordering)
    (base : Fin n ⊕ Bool) (col : ComparisonMarginColumn n anchor) :
    comparisonPartialMarginMatrix v anchor partialSign (.inl base) col =
      comparisonMarginMatrix v anchor fullSign (.inl base) col := by
  cases base with
  | inl i =>
      cases col with
      | inl c => cases c <;> rfl
      | inr u => rfl
  | inr flag =>
      cases flag
      all_goals
        cases col with
        | inl c => cases c <;> rfl
        | inr u => rfl

/-- Unassigned comparison rows impose no condition. -/
theorem comparisonPartialMarginMatrix_none {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (anchor : Fin n)
    (partialSign : ComparisonEquationRow n m → Option Ordering)
    (row : ComparisonEquationRow n m) (flag : Bool)
    (h : partialSign row = none)
    (col : ComparisonMarginColumn n anchor) :
    comparisonPartialMarginMatrix v anchor partialSign
      (.inr (row, flag)) col = 0 := by
  simp [comparisonPartialMarginMatrix, h]

/-- An assigned comparison row is the corresponding total-sign LP row. -/
theorem comparisonPartialMarginMatrix_some {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (anchor : Fin n)
    (partialSign : ComparisonEquationRow n m → Option Ordering)
    (row : ComparisonEquationRow n m) (flag : Bool) (sign : Ordering)
    (h : partialSign row = some sign)
    (col : ComparisonMarginColumn n anchor) :
    comparisonPartialMarginMatrix v anchor partialSign
      (.inr (row, flag)) col =
    comparisonMarginMatrix v anchor (fun _ => sign)
      (.inr (row, flag)) col := by
  simp [comparisonPartialMarginMatrix, h]

end FairDivision.FE
