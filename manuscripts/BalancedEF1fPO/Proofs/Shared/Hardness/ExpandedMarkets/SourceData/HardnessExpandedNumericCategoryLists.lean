import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedInterpolationNumericTag
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Allocation.HardnessExpandedFiniteCategoryLists
import Mathlib.Tactic

/-!
# Copied-market category array from integer-only source tags

This is the semantic array that the costed public market producer must
write. The formula contains no rational arithmetic: it branches on
finite population tags, the three-value source cell tag, and the
integer interpolation endpoint. Both copied-goods and copied-chores
writers consume the same array.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The exact integer-only category formula on named expanded agents
and goods. -/
def expandedNamedNumericCategory
    {n k T d : ℕ}
    (sourceTag : Fin n → Fin n → ℕ)
    (a : ExpandedAgent n k T)
    (g : ExpandedGood n k T d) : ℕ :=
  match g with
  | .inl (.inl (h, _)) =>
      match a with
      | .inl (.inl (i, _)) => sourceTag i h
      | .inl (.inr _) => 0
      | .inr (i, t) =>
          expandedInterpolationNumericCategory T t (sourceTag i h)
  | .inl (.inr _) => 2
  | .inr _ => 0

theorem expandedNamedCategory_eq_numeric
    {n k T d : ℕ} (hT : 0 < T)
    (sourceTag : Fin n → Fin n → ℕ)
    (a : ExpandedAgent n k T)
    (g : ExpandedGood n k T d) :
    expandedNamedCategory sourceTag a g =
      expandedNamedNumericCategory sourceTag a g := by
  rcases g with (g | g)
  · rcases g with (g | g)
    · rcases a with (a | a)
      · rcases a with (a | a)
        · rfl
        · rfl
      · simpa [expandedNamedCategory,
          expandedNamedNumericCategory] using
          expandedInterpolationCategory_eq_numeric
            T hT a.2 (sourceTag a.1 g.1)
    · rfl
  · rfl

/-- The row-major physical copied category array specified using only
finite source tags and integer population arithmetic. -/
def copiedNumericCategoryList
    {n k T d Q : ℕ}
    (sourceTag : Fin n → Fin n → ℕ) : List ℕ :=
  let A := expandedAgentCount n k T
  (copiedCellIndices A (A * Q)).map fun p =>
    expandedNamedNumericCategory sourceTag
      ((expandedAgentCode n k T).symm p.1)
      ((expandedGoodCode n k T d).symm
        ((finProdFinEquiv.symm p.2).1))

theorem copiedNumericCategoryList_length
    {n k T d Q : ℕ}
    (sourceTag : Fin n → Fin n → ℕ) :
    (copiedNumericCategoryList
      (k := k) (T := T) (d := d) (Q := Q)
      sourceTag).length =
      expandedAgentCount n k T *
        (expandedAgentCount n k T * Q) := by
  simp [copiedNumericCategoryList, copiedCellIndices_length]

theorem copiedNumericCategoryList_eq_named
    {n k T d Q : ℕ} (hT : 0 < T)
    (sourceTag : Fin n → Fin n → ℕ) :
    copiedNumericCategoryList
      (k := k) (T := T) (d := d) (Q := Q)
      sourceTag =
    copiedNamedCategoryList
      (k := k) (T := T) (d := d) (Q := Q)
      sourceTag := by
  unfold copiedNumericCategoryList copiedNamedCategoryList
  apply List.map_congr_left
  intro p hp
  exact (expandedNamedCategory_eq_numeric hT sourceTag
    ((expandedAgentCode n k T).symm p.1)
    ((expandedGoodCode n k T d).symm
      ((finProdFinEquiv.symm p.2).1))).symm

/-- Promised source values give precisely the integer-only array used
for the copied public market word. -/
theorem copiedGoodsCategoryList_eq_numeric
    {n k T d Q : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ)
    (hsource : ∀ i h,
      u i h = 0 ∨ u i h = 1 / 2 ∨ u i h = 1) :
    copiedGoodsCategoryList
      (k := k) (T := T) (d := d) (Q := Q) u =
    copiedNumericCategoryList
      (k := k) (T := T) (d := d) (Q := Q)
      (fun i h => expandedEntryCategory (u i h)) := by
  rw [copiedGoodsCategoryList_eq_named u hsource]
  exact (copiedNumericCategoryList_eq_named hT
    (k := k) (d := d) (Q := Q)
    (fun i h => expandedEntryCategory (u i h))).symm

end FairDivision.FE.Hardness
