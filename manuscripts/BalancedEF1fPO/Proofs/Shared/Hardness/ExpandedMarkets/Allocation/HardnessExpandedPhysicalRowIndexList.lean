import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedNumericRowIndex
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedCategoryListIndex
import Mathlib.Tactic

/-!
# Row-major numeric grid-index array

The second array required by the goods and chores bit writers repeats
each expanded agent's common-grid numerator across its physical copied
items. Its flat cursor formula is independent of source valuations.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Full physical row-index array, in the writer's flat order. -/
def expandedPhysicalRowIndexList
    {n k T Q : ℕ} (hT : 0 < T) : List ℕ :=
  let A := expandedAgentCount n k T
  let M := A * Q
  (copiedCellIndices A M).map fun p =>
    expandedNumericRowIndex n k T hT p.1.val

theorem expandedPhysicalRowIndexList_length
    {n k T Q : ℕ} (hT : 0 < T) :
    (expandedPhysicalRowIndexList (n := n)
      (k := k) (T := T) (Q := Q) hT).length =
      expandedAgentCount n k T *
        (expandedAgentCount n k T * Q) := by
  simp [expandedPhysicalRowIndexList,
    copiedCellIndices_length]

theorem expandedPhysicalRowIndexList_get
    {n k T Q : ℕ} (hT : 0 < T)
    (j : ℕ)
    (hj : j < expandedAgentCount n k T *
      (expandedAgentCount n k T * Q)) :
    (expandedPhysicalRowIndexList
      (n := n) (k := k) (T := T) (Q := Q)
      hT)[j]'(by
        simpa [expandedPhysicalRowIndexList_length]
          using hj) =
      expandedNumericRowIndex n k T hT
        (j / (expandedAgentCount n k T * Q)) := by
  let A := expandedAgentCount n k T
  let M := A * Q
  unfold expandedPhysicalRowIndexList
  simp only [List.getElem_map]
  rw [copiedCellIndices_get_row_val A M j hj]

theorem expandedPhysicalRowIndexList_eq_named
    {n k T d Q : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ) :
    expandedPhysicalRowIndexList
      (n := n) (k := k) (T := T) (Q := Q) hT =
      copiedGoodsRowIndexList (k := k) (d := d)
        (Q := Q) hT u := by
  exact (copiedGoodsRowIndexList_eq_numeric hT u).symm

theorem expandedPhysicalRowIndexList_bounded
    {n k T Q : ℕ} (hT : 0 < T) :
    ∀ r ∈ expandedPhysicalRowIndexList
      (n := n) (k := k) (T := T) (Q := Q) hT,
      r ≤ 2 * T := by
  intro r hr
  have heq := expandedPhysicalRowIndexList_eq_named
    (n := n) (k := k) (Q := Q) (d := 0) hT (fun _ _ => (0 : ℚ))
  rw [heq] at hr
  exact copiedGoodsRowIndexList_bounded hT
    (fun _ _ => (0 : ℚ)) r hr

end FairDivision.FE.Hardness
