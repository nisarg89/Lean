import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedNumericPhysicalCategoryList
import Mathlib.Tactic

/-!
# Flat cursor indices of the copied-market category array

The physical array is row-major. A single cursor `j` identifies row
`j/(A Q)` and physical item `j%(A Q)`. These equations let one counted
RAM loop fill the exact target category list.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The explicit nested row-major physical cell list is Mathlib's
finite-product `ofFn` layout. -/
theorem copiedCellIndices_eq_ofFn (A M : ℕ) :
    copiedCellIndices A M =
      List.ofFn (fun j : Fin (A * M) =>
        finProdFinEquiv.symm j) := by
  unfold copiedCellIndices
  rw [List.ofFn_mul]
  have inverse (i : Fin A) (j : Fin M) (h : i.val * M + j.val < A*M) :
      finProdFinEquiv.symm (⟨i.val*M+j.val,h⟩ : Fin (A*M)) = (i,j) := by
    apply finProdFinEquiv.symm_apply_eq.mpr
    apply Fin.ext
    change i.val*M+j.val = j.val+M*i.val
    ring
  simp only [inverse, List.ofFn_eq_map]
  rfl

/-- The flat cursor selects exactly its quotient row and remainder
physical item. -/
theorem copiedCellIndices_get
    (A M j : ℕ) (hj : j < A * M) :
    (copiedCellIndices A M)[j]'(by
      simpa [copiedCellIndices_length] using hj) =
      finProdFinEquiv.symm (⟨j, hj⟩ : Fin (A * M)) := by
  have he := congrArg (fun l : List (Fin A × Fin M) => l[j]?) (copiedCellIndices_eq_ofFn A M)
  have hb : j < (copiedCellIndices A M).length := by simpa only [copiedCellIndices_length] using hj
  rw [List.getElem?_eq_getElem hb] at he
  simpa [hj] using he

theorem copiedCellIndices_get_row_val
    (A M j : ℕ) (hj : j < A * M) :
    ((copiedCellIndices A M)[j]'(by
      simpa [copiedCellIndices_length] using hj)).1.val =
      j / M := by
  rw [copiedCellIndices_get A M j hj]
  rfl

theorem copiedCellIndices_get_item_val
    (A M j : ℕ) (hj : j < A * M) :
    ((copiedCellIndices A M)[j]'(by
      simpa [copiedCellIndices_length] using hj)).2.val =
      j % M := by
  rw [copiedCellIndices_get A M j hj]
  rfl

/-- The numeric category list at a flat cursor is one call of the
physical cell classifier on quotient and remainder indices. -/
theorem expandedNumericPhysicalCategoryList_get
    {n k T d Q : ℕ} (hT : 0 < T)
    (sourceTags : List ℕ)
    (j : ℕ)
    (hj : j < expandedAgentCount n k T *
      (expandedAgentCount n k T * Q)) :
    (expandedNumericPhysicalCategoryList
      (n := n) (k := k) (T := T) (d := d) (Q := Q)
      hT sourceTags)[j]'(by
        simpa [expandedNumericPhysicalCategoryList_length]
          using hj) =
      expandedNumericPhysicalCategory n k T d Q hT
        sourceTags
        (j / (expandedAgentCount n k T * Q))
        (j % (expandedAgentCount n k T * Q)) := by
  let A := expandedAgentCount n k T
  let M := A * Q
  unfold expandedNumericPhysicalCategoryList
  simp only [List.getElem_map]
  rw [copiedCellIndices_get_row_val A M j hj,
    copiedCellIndices_get_item_val A M j hj]

end FairDivision.FE.Hardness
