import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Allocation.HardnessExpandedFiniteCategory
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Allocation.HardnessExpandedGoodsTagTableBridge
import Mathlib.Tactic

/-!
# Physical copied-market category list from finite source tags

The expanded goods and chores writers consume one row-major category
array. This module identifies that array with a direct finite population
case map over the source market's zero/half/one tags. Copy labels do not
affect any tag.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Row-major physical tag list defined solely from the three-value
source tag matrix and the explicit finite market coding. -/
def copiedNamedCategoryList
    {n k T d Q : ℕ}
    (sourceTag : Fin n → Fin n → ℕ) : List ℕ :=
  let A := expandedAgentCount n k T
  (copiedCellIndices A (A * Q)).map fun p =>
    expandedNamedCategory sourceTag
      ((expandedAgentCode n k T).symm p.1)
      ((expandedGoodCode n k T d).symm
        ((finProdFinEquiv.symm p.2).1))

theorem copiedNamedCategoryList_length
    {n k T d Q : ℕ}
    (sourceTag : Fin n → Fin n → ℕ) :
    (copiedNamedCategoryList (k := k) (T := T)
      (d := d) (Q := Q) sourceTag).length =
      expandedAgentCount n k T *
        (expandedAgentCount n k T * Q) := by
  simp [copiedNamedCategoryList, copiedCellIndices_length]

theorem copiedNamedCategoryList_bounded
    {n k T d Q : ℕ}
    (sourceTag : Fin n → Fin n → ℕ)
    (htag : ∀ i h, sourceTag i h ≤ 2) :
    ∀ tag ∈ copiedNamedCategoryList
      (k := k) (T := T) (d := d) (Q := Q) sourceTag,
      tag ≤ 2 := by
  intro tag htagMem
  rcases List.mem_map.mp htagMem with ⟨p, _, rfl⟩
  exact expandedNamedCategory_le_two sourceTag htag
    ((expandedAgentCode n k T).symm p.1)
    ((expandedGoodCode n k T d).symm
      ((finProdFinEquiv.symm p.2).1))

/-- On the restricted-HZ source promise, the category array used by both
physical copied-market writers is the finite source-tag map above. -/
theorem copiedGoodsCategoryList_eq_named
    {n k T d Q : ℕ}
    (u : Fin n → Fin n → ℚ)
    (hsource : ∀ i h,
      u i h = 0 ∨ u i h = 1 / 2 ∨ u i h = 1) :
    copiedGoodsCategoryList
      (k := k) (T := T) (d := d) (Q := Q) u =
      copiedNamedCategoryList
        (k := k) (T := T) (d := d) (Q := Q)
        (fun i h => expandedEntryCategory (u i h)) := by
  unfold copiedGoodsCategoryList copiedNamedCategoryList
  apply List.map_congr_left
  intro p hp
  exact expandedCopiedEntryCategory_eq_named u hsource p.1 p.2

end FairDivision.FE.Hardness
