import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.BoxedFiniteReducedMarginSearch
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.ComparisonPrefixMarginSearch

/-!
# Reduced-Cramer implementation of the FE comparison-prefix oracle

The comparison rows, bounds, and positive-margin objective are unchanged.
Only the full-basis Cramer evaluator is replaced by the reduced one.
Acceptance equivalence is stated existentially because the exact rational
witnesses returned by the two argmax scans need not coincide.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Execute the manuscript's boxed comparison-prefix LP using the
small-order Cramer basis solver. -/
def comparisonPrefixReducedMarginSearch {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (anchor : Fin n) (R : ℚ)
    (k : ℕ) (s : Fin k → Ordering) :
    Option (ComparisonMarginColumn n anchor → ℚ) := by
  letI : LinearOrder (ComparisonMarginRow n m) :=
    finiteEncodingLinearOrder _
  letI : LinearOrder (ComparisonMarginColumn n anchor) :=
    finiteEncodingLinearOrder _
  exact boxedFiniteReducedPositiveMarginSearch
    (comparisonPartialMarginMatrix v anchor
      (comparisonPrefixPartialSign k s))
    comparisonMarginRhs
    (comparisonMarginLower anchor R)
    (comparisonMarginUpper anchor R)
    (Sum.inr ())

/-- The reduced and existing prefix oracles accept the same exact
rational sign prefixes. -/
theorem comparisonPrefixReducedMarginSearch_some_iff {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (anchor : Fin n) (R : ℚ)
    (k : ℕ) (s : Fin k → Ordering) :
    (∃ x, comparisonPrefixReducedMarginSearch v anchor R k s = some x) ↔
      (∃ x, comparisonPrefixMarginSearch v anchor R k s = some x) := by
  letI : LinearOrder (ComparisonMarginRow n m) :=
    finiteEncodingLinearOrder _
  letI : LinearOrder (ComparisonMarginColumn n anchor) :=
    finiteEncodingLinearOrder _
  simpa [comparisonPrefixReducedMarginSearch,
    comparisonPrefixMarginSearch, comparisonPartialMarginSearch] using
    (boxedFiniteReducedPositiveMarginSearch_some_iff
      (comparisonPartialMarginMatrix v anchor
        (comparisonPrefixPartialSign k s))
      comparisonMarginRhs
      (comparisonMarginLower anchor R)
      (comparisonMarginUpper anchor R)
      (Sum.inr ()) (by rfl))

end FairDivision.FE
