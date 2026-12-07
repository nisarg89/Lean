import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Basis.BoxedLPFaceGrid
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ComparisonCommonMarginPositiveComplete
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ComparisonCommonMarginBasisCount

/-! A single rational sample list meeting every realized comparison sign pattern in the box. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.ComparisonFaceGrid

variable {n m : ℕ}
def signAt (s : ComparisonEquationRow n m → Ordering) : ComparisonMarginRow n m → Ordering
  | .inl _ => .eq
  | .inr (r,_) => s r

def row (v : Fin n → Fin m → ℚ) (a : Fin n) (i : ComparisonMarginRow n m) (o : Ordering) :=
  comparisonMarginMatrix v a (fun _ => o) i

theorem row_eq (v : Fin n → Fin m → ℚ) (a : Fin n) (s : ComparisonEquationRow n m → Ordering) :
    (fun i => row v a i (signAt s i)) = comparisonMarginMatrix v a s := by
  funext i j
  cases i with
  | inl i =>
    cases i with
    | inl i => cases j with
      | inl j => cases j <;> rfl
      | inr _ => rfl
    | inr f => cases f <;> cases j with
      | inl j => cases j <;> rfl
      | inr _ => rfl
  | inr p =>
    rcases p with ⟨i,f⟩
    cases f <;> cases j <;> rfl

noncomputable def points (v : Fin n → Fin m → ℚ) (a : Fin n) (R : ℚ) : List (ComparisonMarginColumn n a → ℚ) := by
  letI : LinearOrder (ComparisonMarginRow n m) := finiteEncodingLinearOrder _
  letI : LinearOrder (ComparisonMarginColumn n a) := finiteEncodingLinearOrder _
  exact BoxedLPFaceGrid.points (row v a) comparisonMarginRhs
    (comparisonMarginLower a R) (comparisonMarginUpper a R)

theorem count (v : Fin n → Fin m → ℚ) (a : Fin n) (R : ℚ) :
    (points v a R).length = (3*(2*n+((n+2+m*n.choose 2*2)+2*n)))^(2*n) := by
  letI : LinearOrder (ComparisonMarginRow n m) := finiteEncodingLinearOrder _
  letI : LinearOrder (ComparisonMarginColumn n a) := finiteEncodingLinearOrder _
  rw [points,BoxedLPFaceGrid.count,card_comparisonMarginColumn]
  have hrows : Fintype.card (ComparisonMarginRow n m) = n+2+m*n.choose 2*2 := by
    change Fintype.card ((Fin n ⊕ Bool) ⊕ (ComparisonEquationRow n m × Bool)) = _
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,card_comparisonEquationRow]
  rw [hrows]

theorem covers (v : Fin n → Fin m → ℚ) (a : Fin n) (R : ℚ) (α ξ : Fin n → ℝ)
    (positive : ∀ i, 0 < α i) (normalized : ∑ i, α i=1)
    (anchored : ξ a=0) (bounded : ∀ i, |ξ i| ≤ (R:ℝ)) :
    ∃ x ∈ points v a R,
      (∀ i : Fin n, 0 < x (.inl (.inl i))) ∧ (∑ i, x (.inl (.inl i)))=1 ∧
      comparisonFaceSign v (realWeightsOfComparisonPoint a (comparisonMarginPoint x))
        (realPotentialsOfComparisonPoint a (comparisonMarginPoint x)) = comparisonFaceSign v α ξ := by
  letI : LinearOrder (ComparisonMarginRow n m) := finiteEncodingLinearOrder _
  letI : LinearOrder (ComparisonMarginColumn n a) := finiteEncodingLinearOrder _
  let s := comparisonFaceSign v α ξ
  let A := comparisonMarginMatrix v a s
  let b : ComparisonMarginRow n m → ℚ := comparisonMarginRhs
  let lo := comparisonMarginLower a R
  let hi := comparisonMarginUpper a R
  let μ : ComparisonMarginColumn n a := .inr ()
  obtain ⟨z,hz⟩ := comparisonCommonMarginSearch_complete_of_positive_real_point v a R α ξ
    positive normalized anchored bounded
  have hz' : boxedFinitePositiveMarginSearch A b lo hi μ = some z := hz
  obtain ⟨hzr,hzb,hzt⟩ := boxedFinitePositiveMarginSearch_sound A b lo hi μ rfl z hz'
  have he (i : ComparisonMarginRow n m) : row v a i (signAt s i) = A i :=
    congrFun (row_eq v a s) i
  have hzrow : ∀ i, b i ≤ ∑ j, row v a i (signAt s i) j * z j := by
    simpa only [he] using hzr
  obtain ⟨x,hx,hrows,_,hobj⟩ := BoxedLPFaceGrid.covers (row v a) (signAt s) b lo hi μ z hzrow hzb
  have hrow : ∀ i, b i ≤ ∑ j,A i j * x j := by simpa only [he] using hrows
  have ht := hzt.trans_le hobj
  refine ⟨x,hx,?_,?_,comparisonMargin_solution_faceSign v a s x hrow ht⟩
  · intro i
    have hs := hrow (.inl (.inl i))
    change comparisonMarginRhs _ ≤ ∑ j, comparisonMarginMatrix v a s (.inl (.inl i)) j * x j at hs
    rw [comparisonMargin_weight_row_eval] at hs
    change 0 ≤ x (.inl (.inl i)) - x (.inr ()) at hs
    change 0 < x (.inr ()) at ht
    linarith
  · have h₁ := hrow (.inl (.inr false))
    have h₂ := hrow (.inl (.inr true))
    change comparisonMarginRhs _ ≤ ∑ j, comparisonMarginMatrix v a s (.inl (.inr false)) j * x j at h₁
    change comparisonMarginRhs _ ≤ ∑ j, comparisonMarginMatrix v a s (.inl (.inr true)) j * x j at h₂
    rw [comparisonMargin_sum_row_eval] at h₁ h₂
    simp [comparisonMarginRhs] at h₁ h₂
    linarith

end FairDivision.FE.MixedManna.ComparisonFaceGrid
