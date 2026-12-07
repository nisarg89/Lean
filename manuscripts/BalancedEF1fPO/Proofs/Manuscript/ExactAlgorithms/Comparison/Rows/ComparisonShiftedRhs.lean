import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Comparison.Rows.ComparisonGridIndex

/-! Closed formulas for the shifted right-hand side of each selected comparison equation. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.ComparisonShiftedRhs
variable {n m : ℕ}
def orientation (o : Ordering) (negRow : Bool) (x : ℚ) :=
  if negRow then (if o=.eq then -x else 0) else (if o=.lt then -x else x)
def potential (a i : Fin n) (R : ℚ) := if i=a then 0 else -R
def rhs (a : Fin n) (R : ℚ) (o : Ordering) : ComparisonMarginRow n m → ℚ
  | .inl (.inl _) => 0
  | .inl (.inr f) => if f then -1 else 1
  | .inr ((_, ⟨(i,j),_⟩),f) => -orientation o f (potential a j R-potential a i R)
theorem exact_rhs (v : Fin n → Fin m → ℚ) (a : Fin n) (R : ℚ) (o : Ordering) (i : ComparisonMarginRow n m) :
    comparisonMarginRhs i - ∑ j, ComparisonFaceGrid.row v a i o j * comparisonMarginLower a R j =
      rhs a R o i := by
  classical
  have mask (i : Fin n) : (∑ t : {k : Fin n // k ≠ a}, (if t.val=i then (1:ℚ) else 0)*(-R))=potential a i R := by
    by_cases hi : i=a
    · subst i
      have hne : ∀ t : {k : Fin n // k≠a}, t.val ≠ a := fun t => t.property
      simp [potential,hne]
    · let k : {j : Fin n // j≠a} := ⟨i,hi⟩
      have h (t : {j : Fin n // j≠a}) : (t.val=i)↔t=k := by simp [k,Subtype.ext_iff]
      simp [h,potential,hi,Finset.sum_ite_eq',ite_mul]
  rcases i with (i|f) | ⟨⟨g,⟨⟨i,j⟩,hij⟩⟩,f⟩
  · rw [ComparisonFaceGrid.row,comparisonMargin_weight_row_eval]
    simp [rhs,comparisonMarginRhs,comparisonMarginValue,comparisonMarginLower]
  · rw [ComparisonFaceGrid.row,comparisonMargin_sum_row_eval]
    cases f <;> simp [rhs,comparisonMarginRhs,comparisonMarginLower]
  · have hbase : (∑ k : {t : Fin n // t ≠ a},
        ((if k.val=j then (1:ℚ) else 0) - (if k.val=i then 1 else 0))*(-R)) =
        potential a j R-potential a i R := by
      simp only [sub_mul,Finset.sum_sub_distrib,mask]
    simp only [mul_neg,Finset.sum_neg_distrib] at hbase
    cases f <;> cases o <;>
      simp [ComparisonFaceGrid.row,comparisonMarginMatrix,comparisonMarginRhs,comparisonMarginLower,rhs,
        orientation,comparisonEquationMatrix,Fintype.sum_sum_type,neg_mul,Finset.sum_neg_distrib] <;> linarith only [hbase]
end FairDivision.FE.MixedManna.ComparisonShiftedRhs
