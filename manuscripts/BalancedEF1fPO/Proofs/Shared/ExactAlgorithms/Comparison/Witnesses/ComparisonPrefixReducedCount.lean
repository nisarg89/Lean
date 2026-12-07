import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.ComparisonPrefixReducedMarginSearch
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ComparisonCommonMarginBasisCount

/-!
# Candidate count for the reduced comparison-prefix LP

The reduced scanner uses exactly the same finite list of full column bases as
`comparisonPrefixMarginSearch`. Its per-basis determinant order is bounded in
`BoxedWeakReducedSetup`; this file counts basis attempts only. The filtered
feasible-candidate list can only be shorter.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The basis list actually traversed by the reduced comparison-prefix
scanner has fixed-agent polynomial length. -/
theorem comparisonPrefixReduced_basisCount_le {n m : ℕ}
    (anchor : Fin n) :
    (standardBasisCandidateList
      (Fintype.card (ComparisonMarginRow n m) +
        Fintype.card (ComparisonMarginColumn n anchor))
      (Fintype.card (ComparisonMarginColumn n anchor) +
        (Fintype.card (ComparisonMarginRow n m) +
          Fintype.card (ComparisonMarginColumn n anchor)))).length ≤
      (Fintype.card (ComparisonMarginRow n m) + 2 * n + 1) ^ (2 * n) :=
  comparisonMarginBasis_candidateCount_le n m anchor

/-- The Cramer square selected from each traversed basis has order at most
the `2n` original comparison coordinates. -/
theorem comparisonPrefixReduced_squareOrder_le {n m : ℕ}
    (anchor : Fin n)
    (S : Finset (Fin
      (Fintype.card (ComparisonMarginColumn n anchor) +
        (Fintype.card (ComparisonMarginRow n m) +
          Fintype.card (ComparisonMarginColumn n anchor))))) :
    (boxedBasisVariableColumns S).card ≤ 2 * n := by
  calc
    (boxedBasisVariableColumns S).card ≤
        Fintype.card (ComparisonMarginColumn n anchor) :=
      boxedBasisVariableColumns_card_le S
    _ = 2 * n := card_comparisonMarginColumn anchor

end FairDivision.FE
