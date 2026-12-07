import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedNumericPhysicalCategory
import Mathlib.Tactic

/-!
# Integer row-index array for the FE physical copied market

The goods and chores table writers share one integer interpolation
index per physical row. This file computes it from the natural expanded
row number and shows that it is the row index in the named market. The
same row value is repeated for every physical copy of every good.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The common-grid numerator for a natural expanded row number. -/
def expandedNumericRowIndex
    (n k T : ℕ) (hT : 0 < T) (row : ℕ) : ℕ :=
  let originals := n * k
  if row < originals then T
  else if row < 2 * originals then 0
  else
    let t := numericInterpolationIndex T hT
      (row - 2 * originals)
    if t.val < T then 2 * (t.val + 1)
    else t.val + 1 - T

/-- The numeric formula agrees pointwise with the common-grid index of
the manuscript's three named agent populations. -/
theorem expandedNumericRowIndex_named
    {n k T : ℕ} (hT : 0 < T)
    (a : ExpandedAgent n k T) :
    expandedNumericRowIndex n k T hT
      ((expandedAgentCode n k T) a).val =
      (expandedGridMiddleIndex hT a).val := by
  rcases a with (a | a)
  · rcases a with (a | a)
    · rcases a with ⟨i, c⟩
      have hrowVal := expandedAgentCode_original_val
        (T := T) i c
      have hrow : k * i.val + c.val < n * k :=
        copiedBlockIndex_lt i c
      simp [expandedNumericRowIndex,
        expandedGridMiddleIndex, hrowVal, hrow]
    · rcases a with ⟨i, c⟩
      have hrowVal := expandedAgentCode_reference_val
        (T := T) i c
      have hsmall : k * i.val + c.val < n * k :=
        copiedBlockIndex_lt i c
      have hrowLow :
          ¬ n * k + k * i.val + c.val < n * k := by
        omega
      have hrowHigh :
          n * k + k * i.val + c.val < 2 * (n * k) := by
        omega
      simp [expandedNumericRowIndex,
        expandedGridMiddleIndex,
        hrowVal, hrowLow, hrowHigh]
  · rcases a with ⟨i, t⟩
    have hrowVal := expandedAgentCode_interpolation_val
      (k := k) i t
    have hrowLow :
        ¬ 2 * n * k + (2 * T - 1) * i.val + t.val <
          n * k := by rw [Nat.mul_assoc]; omega
    have hrowMiddle :
        ¬ 2 * n * k + (2 * T - 1) * i.val + t.val <
          2 * (n * k) := by rw [Nat.mul_assoc]; omega
    have hoff := interpolationBlock_div_mod
      (n := n) (k := k) hT i t
    simp [expandedNumericRowIndex,
      expandedGridMiddleIndex,
      hrowVal, hrowLow, hrowMiddle,
      hoff.2]
    split <;> simp_all

/-- The natural row formula is the physical row-index list consumed by
both public table writers. -/
theorem copiedGoodsRowIndexList_eq_numeric
    {n k T d Q : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ) :
    copiedGoodsRowIndexList
      (k := k) (d := d) (Q := Q) hT u =
      (copiedCellIndices
        (expandedAgentCount n k T)
        (expandedAgentCount n k T * Q)).map fun p =>
          expandedNumericRowIndex n k T hT p.1.val := by
  unfold copiedGoodsRowIndexList
  apply List.map_congr_left
  intro p hp
  let a := (expandedAgentCode n k T).symm p.1
  have hi : ((expandedAgentCode n k T) a).val = p.1.val := by
    simp [a]
  simpa only [expandedCopiedRowIndex, a, hi] using
    (expandedNumericRowIndex_named hT a).symm

end FairDivision.FE.Hardness
