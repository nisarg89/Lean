import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedNumericPhysicalCategory
import Mathlib.Tactic

/-!
# Full physical category array from one numeric cell classifier

This list is the exact semantic output of a counted physical loop over
all copied-market cells. The equality below connects that loop's
natural-index specification to the category array consumed by both
public goods and chores instance writers.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Row-major physical categories computed from one represented flat
source-tag matrix by the integer-only cell formula. -/
def expandedNumericPhysicalCategoryList
    {n k T d Q : ℕ} (hT : 0 < T)
    (sourceTags : List ℕ) : List ℕ :=
  let A := expandedAgentCount n k T
  (copiedCellIndices A (A * Q)).map fun p =>
    expandedNumericPhysicalCategory n k T d Q hT
      sourceTags p.1.val p.2.val

theorem expandedNumericPhysicalCategoryList_length
    {n k T d Q : ℕ} (hT : 0 < T)
    (sourceTags : List ℕ) :
    (expandedNumericPhysicalCategoryList
      (n := n) (k := k) (T := T) (d := d) (Q := Q)
      hT sourceTags).length =
      expandedAgentCount n k T *
        (expandedAgentCount n k T * Q) := by
  simp [expandedNumericPhysicalCategoryList,
    copiedCellIndices_length]

/-- The numeric array is exactly the named population-case array on
every canonical source tag matrix. -/
theorem expandedNumericPhysicalCategoryList_eq_named
    {n k T d Q : ℕ} (hT : 0 < T)
    (hk : 0 < k) (hQ : 0 < Q)
    (sourceTag : Fin n → Fin n → ℕ) :
    expandedNumericPhysicalCategoryList
      (n := n) (k := k) (T := T) (d := d) (Q := Q)
      hT (sourceTagArrayWords sourceTag) =
      copiedNumericCategoryList
        (k := k) (T := T) (d := d) (Q := Q)
        sourceTag := by
  unfold expandedNumericPhysicalCategoryList
    copiedNumericCategoryList
  apply List.map_congr_left
  intro p hp
  exact expandedNumericPhysicalCategory_named
    hT hk hQ sourceTag p.1 p.2

/-- Under the restricted-HZ three-value promise, the numeric physical
array is precisely the one fed to the copied-goods and copied-chores
public writers. -/
theorem expandedNumericPhysicalCategoryList_eq_goodsTags
    {n k T d Q : ℕ} (hT : 0 < T)
    (hk : 0 < k) (hQ : 0 < Q)
    (u : Fin n → Fin n → ℚ)
    (hsource : ∀ i h,
      u i h = 0 ∨ u i h = 1 / 2 ∨ u i h = 1) :
    expandedNumericPhysicalCategoryList
      (n := n) (k := k) (T := T) (d := d) (Q := Q)
      hT (rationalSourceTagArray u) =
      copiedGoodsCategoryList
        (k := k) (T := T) (d := d) (Q := Q) u := by
  rw [show rationalSourceTagArray u =
    sourceTagArrayWords
      (fun i h => expandedEntryCategory (u i h)) from rfl]
  rw [expandedNumericPhysicalCategoryList_eq_named
    hT hk hQ]
  exact (copiedGoodsCategoryList_eq_numeric
    hT u hsource).symm

end FairDivision.FE.Hardness
