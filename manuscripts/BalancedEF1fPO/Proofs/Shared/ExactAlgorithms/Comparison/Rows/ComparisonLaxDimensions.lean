import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxProgram
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ComparisonCommonMarginBasisCount

/-! Exact dimensions of the comparison LP. These original definitions and
proofs are shared by its semantic adapter and physical query writer. -/

set_option autoImplicit false

namespace FairDivision.FE

/-- Exact dimensions of the split-variable common-margin program. -/
def comparisonLaxRows (n m : ℕ) (anchor : Fin n) : ℕ :=
  Fintype.card (ComparisonLaxSplitRow n m anchor)

def comparisonLaxColumns (n : ℕ) (anchor : Fin n) : ℕ :=
  Fintype.card (ComparisonLaxSplitVar n anchor)

def comparisonLaxEntryCount (n m : ℕ) (anchor : Fin n) : ℕ :=
  comparisonLaxRows n m anchor * comparisonLaxColumns n anchor +
    comparisonLaxRows n m anchor + comparisonLaxColumns n anchor

/-- Four nonnegative split variables for each agent. -/
theorem comparisonLaxColumns_eq (n : ℕ) (anchor : Fin n) :
    comparisonLaxColumns n anchor = 4 * n := by
  change Fintype.card (ComparisonMarginColumn n anchor ⊕
    ComparisonMarginColumn n anchor) = 4*n
  rw [Fintype.card_sum,card_comparisonMarginColumn]
  omega

/-- A linear number of rows in the item count for fixed agent count. -/
theorem comparisonLaxRows_eq (n m : ℕ) (anchor : Fin n) :
    comparisonLaxRows n m anchor =
      5 * n + 2 + 2 * (m * n.choose 2) := by
  have hOriginal:Fintype.card (ComparisonMarginRow n m)=
      n+2+2*(m*n.choose 2):=by
    change Fintype.card ((Fin n ⊕ Bool) ⊕ (ComparisonEquationRow n m × Bool))=_
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,
      card_comparisonEquationRow]
    simp only [Fintype.card_fin,Fintype.card_bool]
    ring
  change Fintype.card (ComparisonMarginRow n m ⊕
    (ComparisonMarginColumn n anchor × Bool))=_
  rw [Fintype.card_sum,Fintype.card_prod,hOriginal,
    card_comparisonMarginColumn,Fintype.card_bool]
  omega

end FairDivision.FE
