import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Comparison.Basis.BoxedIndexedSampling
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Comparison.Regions.ComparisonFaceGrid

/-! Arithmetic indexing of all comparison margin rows with dummy rows for non-increasing pairs. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.ComparisonGridIndex
def rows (n m : ℕ) := (n+2)+(m*(n*n))*2
def cols (p : ℕ) := ((p+1)+p)+1
def column (p : ℕ) : Fin (cols p) ≃ ComparisonMarginColumn (p+1) 0 :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr
    (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) (finSuccAboveEquiv 0)))
    Lax109476Proofs.CertificateSearch.unitFin.symm)
def row (n m : ℕ) (index : Fin (rows n m)) : ComparisonMarginRow n m :=
  match finSumFinEquiv.symm index with
  | .inl k => .inl ((Equiv.sumCongr (Equiv.refl _) finTwoEquiv) (finSumFinEquiv.symm k))
  | .inr k =>
    let (block,flag) := (finProdFinEquiv.symm k : Fin (m*(n*n)) × Fin 2)
    let (g,pair) := (finProdFinEquiv.symm block : Fin m × Fin (n*n))
    let (i,j) := (finProdFinEquiv.symm pair : Fin n × Fin n)
    if h : i<j then .inr ((g,⟨(i,j),h⟩), finTwoEquiv flag) else .inl (.inr false)
theorem row_surjective (n m : ℕ) : Function.Surjective (row n m) := by
  intro r
  rcases r with (i|flag) | ⟨⟨g,⟨⟨i,j⟩,h⟩⟩,flag⟩
  · exact ⟨finSumFinEquiv (.inl (finSumFinEquiv (.inl i))),by simp [row]⟩
  · exact ⟨finSumFinEquiv (.inl (finSumFinEquiv (.inr (finTwoEquiv.symm flag)))),by simp [row]⟩
  · exact ⟨finSumFinEquiv (.inr (finProdFinEquiv (finProdFinEquiv (g,finProdFinEquiv (i,j)),finTwoEquiv.symm flag))),by simp [row,h]⟩
theorem covers {p m : ℕ} (v : Fin (p+1) → Fin m → ℚ) (R : ℚ)
    (s : ComparisonEquationRow (p+1) m → Ordering) (x : ComparisonMarginColumn (p+1) 0 → ℚ)
    (h : ∀i, comparisonMarginRhs i≤∑j,comparisonMarginMatrix v 0 s i j*x j)
    (hb : ∀j,comparisonMarginLower 0 R j≤x j ∧ x j≤comparisonMarginUpper 0 R j) :
    ∃ k : BoxedIndexedSampling.Code (rows (p+1) m) (cols p),
      let y := BoxedIndexedSampling.sample (row (p+1) m) (column p) (ComparisonFaceGrid.row v 0)
        comparisonMarginRhs (comparisonMarginLower 0 R) (comparisonMarginUpper 0 R) k
      (∀i,comparisonMarginRhs i≤∑j,comparisonMarginMatrix v 0 s i j*y j) ∧
      (∀j,comparisonMarginLower 0 R j≤y j ∧ y j≤comparisonMarginUpper 0 R j) ∧ x (.inr ())≤y (.inr ()) := by
  have eq := ComparisonFaceGrid.row_eq v 0 s
  have orig (i : ComparisonMarginRow (p+1) m) := congrFun eq i
  simpa only [orig] using BoxedIndexedSampling.covers (row (p+1) m) (row_surjective _ _) (column p)
    (ComparisonFaceGrid.row v 0) comparisonMarginRhs (comparisonMarginLower 0 R) (comparisonMarginUpper 0 R)
    (ComparisonFaceGrid.signAt s) x (.inr ()) (by simpa only [orig] using h) hb
end FairDivision.FE.MixedManna.ComparisonGridIndex
