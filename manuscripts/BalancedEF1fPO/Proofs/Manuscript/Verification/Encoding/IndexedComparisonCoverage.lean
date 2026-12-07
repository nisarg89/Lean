import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Comparison.Rows.ComparisonGridIndex
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentUniformEnvelopeData

/-! Uniform budget and strict comparison coverage in the literal binary solver's coordinate order. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.IndexedComparisonCoverage
open ComparisonGridIndex FixedAgentUniformWorkBounds
variable {p m : ℕ}
abbrev Code (p m : ℕ) := BoxedIndexedSampling.Code (rows (p+1) m) (cols p)
noncomputable def point (v : Fin (p+1) → Fin m → ℚ) (R : ℚ) (k : Code p m) :=
  BoxedIndexedSampling.sample (row (p+1) m) (column p) (ComparisonFaceGrid.row v 0)
        comparisonMarginRhs (comparisonMarginLower 0 R) (comparisonMarginUpper 0 R) k
theorem count (p m : ℕ) : ((cols p+(rows (p+1) m+cols p))^(cols p))*(3^(cols p)) ≤
    (base (p+1) m)^(16*((p+1)+1)) := by
  let n := p+1
  let B := base n m
  have hB : 2 ≤ B := base_two_le _ _
  have hn : n ≤ B := Nat.le_trans (Nat.le_succ n) (base_agent_le _ _)
  have hm : m ≤ B := Nat.le_trans (Nat.le_succ m) (base_item_le _ _)
  have h3 : m*(n*n) ≤ B^3 := by
    simpa [pow_succ,Nat.mul_assoc] using (Nat.mul_le_mul hm (Nat.mul_le_mul hn hn))
  have hB3 : B ≤ B^3 := by simpa using Nat.pow_le_pow_right (by omega : 1≤B) (by decide : 1≤3)
  have h32 : 32 ≤ B^5 := by simpa using Nat.pow_le_pow_left hB 5
  have hc : cols p=2*n := by dsimp [cols,n]; omega
  have hK : (cols p+(rows n m+cols p))*3 ≤ B^3*B^5 := by
    apply le_trans _ (Nat.mul_le_mul_left (B^3) h32)
    unfold rows
    rw [hc]
    omega
  rw [←mul_pow]
  calc
    _ ≤ (B^3*B^5)^(cols p) := Nat.pow_le_pow_left hK _
    _ = B^(16*n) := by rw [hc,←pow_add,←pow_mul]; congr 1; ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega : 1≤B) (by change 16*n≤16*(n+1); omega)
theorem covers (v : Fin (p+1) → Fin m → ℚ) (R : ℚ) (α ξ : Fin (p+1) → ℝ)
    (pos : ∀i,0<α i) (norm : ∑i,α i=1) (anch : ξ 0=0) (bound : ∀i,|ξ i|≤(R:ℝ)) :
    ∃ k : Code p m, let y:=point v R k
      (∀ i : Fin (p+1), 0 < y (.inl (.inl i))) ∧ (∑ i, y (.inl (.inl i)))=1 ∧
      comparisonFaceSign v (realWeightsOfComparisonPoint 0 (comparisonMarginPoint y))
        (realPotentialsOfComparisonPoint 0 (comparisonMarginPoint y)) = comparisonFaceSign v α ξ := by
  letI : LinearOrder (ComparisonMarginRow (p+1) m) := finiteEncodingLinearOrder _
  letI : LinearOrder (ComparisonMarginColumn (p+1) (0:Fin (p+1))) := finiteEncodingLinearOrder _
  let s := comparisonFaceSign v α ξ
  obtain ⟨z,hz⟩ := comparisonCommonMarginSearch_complete_of_positive_real_point v 0 R α ξ pos norm anch bound
  obtain ⟨hr,hb,ht⟩ := boxedFinitePositiveMarginSearch_sound (comparisonMarginMatrix v 0 s)
    comparisonMarginRhs (comparisonMarginLower 0 R) (comparisonMarginUpper 0 R) (.inr ()) rfl z hz
  obtain ⟨k,hrow,_,hobj⟩ := ComparisonGridIndex.covers v R s z hr hb
  have ht' : 0<point v R k (.inr ()) := ht.trans_le hobj
  refine ⟨k,?_,?_,comparisonMargin_solution_faceSign v 0 s _ hrow ht'⟩
  · intro i
    have h := hrow (.inl (.inl i))
    change comparisonMarginRhs _ ≤ ∑j, comparisonMarginMatrix v 0 s (.inl (.inl i)) j * point v R k j at h
    rw [comparisonMargin_weight_row_eval] at h
    change 0≤point v R k (.inl (.inl i))-point v R k (.inr ()) at h
    linarith
  · have h₁ := hrow (.inl (.inr false))
    have h₂ := hrow (.inl (.inr true))
    change comparisonMarginRhs _ ≤ ∑j, comparisonMarginMatrix v 0 s (.inl (.inr false)) j * point v R k j at h₁
    change comparisonMarginRhs _ ≤ ∑j, comparisonMarginMatrix v 0 s (.inl (.inr true)) j * point v R k j at h₂
    rw [comparisonMargin_sum_row_eval] at h₁ h₂
    simp [comparisonMarginRhs] at h₁ h₂
    linarith
end FairDivision.FE.MixedManna.IndexedComparisonCoverage
