import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ComparisonPartialMarginRows

/-!
# Computable prefix oracle for FE comparison-face traversal

The manuscript's incremental arrangement search orders the finitely many
item-agent comparison rows. At a prefix of length `k`, the strict-margin LP
constrains exactly those first `k` rows; the remaining comparison rows are
vacuous. The row numbering uses the same constructive finite encoding as the
rational LP scanner.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Assign the first `k` numbered comparisons and leave later rows free. -/
def comparisonPrefixPartialSign {n m : ℕ} (k : ℕ)
    (s : Fin k → Ordering) :
    ComparisonEquationRow n m → Option Ordering := by
  letI : LinearOrder (ComparisonEquationRow n m) :=
    finiteEncodingLinearOrder _
  exact fun row =>
    let j := (weakRowEquiv (ComparisonEquationRow n m)).symm row
    if h : j.val < k then some (s ⟨j.val, h⟩) else none

/-- Exact rational common-margin test for an assigned comparison prefix. -/
def comparisonPrefixMarginSearch {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (anchor : Fin n) (R : ℚ)
    (k : ℕ) (s : Fin k → Ordering) :
    Option (ComparisonMarginColumn n anchor → ℚ) :=
  comparisonPartialMarginSearch v anchor R
    (comparisonPrefixPartialSign k s)

/-- A numbered comparison within the prefix receives its specified sign. -/
theorem comparisonPrefixPartialSign_assigned {n m : ℕ}
    (k : ℕ) (s : Fin k → Ordering)
    (i : Fin k)
    (hi : i.val < Fintype.card (ComparisonEquationRow n m)) :
    letI : LinearOrder (ComparisonEquationRow n m) :=
      finiteEncodingLinearOrder _
    comparisonPrefixPartialSign k s
      (weakRowEquiv (ComparisonEquationRow n m) ⟨i.val, hi⟩) = some (s i) := by
  letI : LinearOrder (ComparisonEquationRow n m) :=
    finiteEncodingLinearOrder _
  simp [comparisonPrefixPartialSign, i.isLt, Fin.ext_iff]

end FairDivision.FE
