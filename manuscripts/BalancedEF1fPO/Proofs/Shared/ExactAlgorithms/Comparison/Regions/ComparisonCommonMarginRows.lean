import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.BoxedFiniteMarginSearch
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Rows.ComparisonBoxRows
import BalancedEF1fPO.Proofs.Shared.Verification.Rational.FiniteEncodingOrder

/-!
# Common-margin LP for FE comparison faces

The manuscript's Section 5 checks a ternary comparison face by one LP. Its
variables are normalized welfare weights, anchored row potentials, and a
common nonnegative margin `t`. Every strict comparison and every positive
weight must beat the same `t`; equality signs have two weak zero rows.
The weight sum is represented by two weak rows. Coordinate bounds put
weights in `[0,1]`, anchored potentials in `[-R,R]`, and `t` in `[0,1]`.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Anchored comparison coordinates plus one common margin variable. -/
abbrev ComparisonMarginColumn (n : ℕ) (anchor : Fin n) :=
  ComparisonEquationColumn n anchor ⊕ Unit

/-- Weight-positivity rows, two weight-sum rows, and two rows for every
pairwise comparison sign. -/
abbrev ComparisonMarginRow (n m : ℕ) :=
  (Fin n ⊕ Bool) ⊕ (ComparisonEquationRow n m × Bool)

/-- Coefficients of the common-margin LP, in `b ≤ A x` convention. -/
def comparisonMarginMatrix {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (anchor : Fin n)
    (sign : ComparisonEquationRow n m → Ordering) :
    ComparisonMarginRow n m → ComparisonMarginColumn n anchor → ℚ
  | .inl (.inl i), .inl (.inl j) => if i = j then 1 else 0
  | .inl (.inl _), .inl (.inr _) => 0
  | .inl (.inl _), .inr _ => -1
  | .inl (.inr false), .inl (.inl _) => 1
  | .inl (.inr true), .inl (.inl _) => -1
  | .inl (.inr _), .inl (.inr _) => 0
  | .inl (.inr _), .inr _ => 0
  | .inr (row, false), .inl col =>
      if sign row = .lt then -(comparisonEquationMatrix v anchor row col)
      else comparisonEquationMatrix v anchor row col
  | .inr (row, true), .inl col =>
      if sign row = .eq then -(comparisonEquationMatrix v anchor row col)
      else 0
  | .inr (row, false), .inr _ =>
      if sign row = .eq then 0 else -1
  | .inr (_, true), .inr _ => 0

/-- Right-hand sides: `∑ α=1` is the pair `∑ α≥1`, `-∑ α≥-1`; all
other rows have zero right-hand side. -/
def comparisonMarginRhs {n m : ℕ} :
    ComparisonMarginRow n m → ℚ
  | .inl (.inr false) => 1
  | .inl (.inr true) => -1
  | _ => 0

/-- Lower bounds for the weights, anchored potentials, and common margin. -/
def comparisonMarginLower {n : ℕ} (anchor : Fin n) (R : ℚ) :
    ComparisonMarginColumn n anchor → ℚ
  | .inl (.inl _) => 0
  | .inl (.inr _) => -R
  | .inr _ => 0

/-- Upper bounds for the weights, anchored potentials, and common margin. -/
def comparisonMarginUpper {n : ℕ} (anchor : Fin n) (R : ℚ) :
    ComparisonMarginColumn n anchor → ℚ
  | .inl (.inl _) => 1
  | .inl (.inr _) => R
  | .inr _ => 1

/-- Exact search for a normalized anchored point in a prescribed
comparison face. The row and column order is induced by an explicit
encoding into natural numbers; basis enumeration remains exponential. -/
def comparisonCommonMarginSearch {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (anchor : Fin n)
    (R : ℚ) (sign : ComparisonEquationRow n m → Ordering) :
    Option (ComparisonMarginColumn n anchor → ℚ) := by
  letI : LinearOrder (ComparisonMarginRow n m) :=
    finiteEncodingLinearOrder _
  letI : LinearOrder (ComparisonMarginColumn n anchor) :=
    finiteEncodingLinearOrder _
  exact boxedFinitePositiveMarginSearch
    (comparisonMarginMatrix v anchor sign)
    comparisonMarginRhs
    (comparisonMarginLower anchor R)
    (comparisonMarginUpper anchor R)
    (Sum.inr ())

end FairDivision.FE
