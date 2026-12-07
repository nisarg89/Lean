import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedNumericCategoryLists
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessSourceNaturalMatrixCore
import Mathlib.Tactic

/-!
# Flat represented source-tag matrix for the FE copied-market producer

The source market is square. Its three-value tags are stored row-major
in one natural array; a cell `(i,h)` occupies offset `n*i+h`. This is
the input representation for the finite copied-market category program.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

theorem sourceTagArrayWords_bounded {n : ℕ}
    (sourceTag : Fin n → Fin n → ℕ)
    (htag : ∀ i h, sourceTag i h ≤ 2) :
    ∀ t ∈ sourceTagArrayWords sourceTag, t ≤ 2 := by
  intro t ht
  rcases List.mem_ofFn.mp ht with ⟨x, rfl⟩
  exact htag (finProdFinEquiv.symm x).1
    (finProdFinEquiv.symm x).2

/-- The canonical source-tag array of a promised rational market. -/
def rationalSourceTagArray {n : ℕ}
    (u : Fin n → Fin n → ℚ) : List ℕ :=
  sourceTagArrayWords (fun i h => expandedEntryCategory (u i h))

theorem rationalSourceTagArray_length {n : ℕ}
    (u : Fin n → Fin n → ℚ) :
    (rationalSourceTagArray u).length = n * n :=
  sourceTagArrayWords_length _

theorem rationalSourceTagArray_bounded {n : ℕ}
    (u : Fin n → Fin n → ℚ) :
    ∀ t ∈ rationalSourceTagArray u, t ≤ 2 := by
  exact sourceTagArrayWords_bounded _
    (fun i h => expandedEntryCategory_le_two (u i h))

end FairDivision.FE.Hardness
