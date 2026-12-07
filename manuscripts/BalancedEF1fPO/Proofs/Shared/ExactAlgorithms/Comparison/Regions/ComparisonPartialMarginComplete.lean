import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ComparisonPartialMarginRows
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ComparisonCommonMarginPositiveComplete

/-!
# Completeness of the FE strict-margin prefix oracle

A real normalized point satisfying an assigned sign prefix has a complete
comparison signature. The compiled total-sign common-margin search returns a
rational point on that complete face. The partial LP deletes precisely the
unassigned comparison constraints, so its own exact search also succeeds.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Any successful total-face search supplies a feasible witness for a
matching partial-face search. -/
theorem comparisonPartialMarginSearch_complete_of_fullSearch
    {n m : ℕ} (v : Fin n → Fin m → ℚ) (anchor : Fin n) (R : ℚ)
    (partialSign : ComparisonEquationRow n m → Option Ordering)
    (fullSign : ComparisonEquationRow n m → Ordering)
    (hmatch : ∀ row sign, partialSign row = some sign →
      fullSign row = sign)
    (x : ComparisonMarginColumn n anchor → ℚ)
    (hx : comparisonCommonMarginSearch v anchor R fullSign = some x) :
    ∃ y : ComparisonMarginColumn n anchor → ℚ,
      comparisonPartialMarginSearch v anchor R partialSign = some y := by
  letI : LinearOrder (ComparisonMarginRow n m) :=
    finiteEncodingLinearOrder _
  letI : LinearOrder (ComparisonMarginColumn n anchor) :=
    finiteEncodingLinearOrder _
  have hx' : boxedFinitePositiveMarginSearch
      (comparisonMarginMatrix v anchor fullSign) comparisonMarginRhs
      (comparisonMarginLower anchor R) (comparisonMarginUpper anchor R)
      (.inr ()) = some x := hx
  obtain ⟨hrows, hbox, ht⟩ :=
    boxedFinitePositiveMarginSearch_sound
      (comparisonMarginMatrix v anchor fullSign) comparisonMarginRhs
      (comparisonMarginLower anchor R) (comparisonMarginUpper anchor R)
      (.inr ()) (by rfl) x hx'
  have hpartial : ∀ row : ComparisonMarginRow n m,
      comparisonMarginRhs row ≤
        ∑ col, comparisonPartialMarginMatrix v anchor partialSign row col * x col := by
    intro row
    rcases row with base | ⟨pair, flag⟩
    · have hsum :
          (∑ col, comparisonPartialMarginMatrix v anchor partialSign
            (.inl base) col * x col) =
          ∑ col, comparisonMarginMatrix v anchor fullSign
            (.inl base) col * x col := by
        apply Finset.sum_congr rfl
        intro col _
        rw [comparisonPartialMarginMatrix_base]
      rw [hsum]
      exact hrows (.inl base)
    · cases hs : partialSign pair with
      | none =>
          simp [comparisonPartialMarginMatrix, hs, comparisonMarginRhs]
      | some sign =>
          have heq := hmatch pair sign hs
          have hsum :
              (∑ col, comparisonPartialMarginMatrix v anchor partialSign
                (.inr (pair, flag)) col * x col) =
              ∑ col, comparisonMarginMatrix v anchor fullSign
                (.inr (pair, flag)) col * x col := by
            apply Finset.sum_congr rfl
            intro col _
            cases flag <;> cases col <;>
              simp [comparisonPartialMarginMatrix, hs,
                comparisonMarginMatrix, heq]
          rw [hsum]
          exact hrows (.inr (pair, flag))
  obtain ⟨y, hy, _, _, _⟩ :=
    boxedFinitePositiveMarginSearch_complete
      (comparisonPartialMarginMatrix v anchor partialSign)
      comparisonMarginRhs
      (comparisonMarginLower anchor R) (comparisonMarginUpper anchor R)
      (.inr ()) (by rfl) x hpartial hbox ht
  exact ⟨y, hy⟩

/-- The exact partial-sign LP accepts every prefix realized by a bounded
normalized real point with strictly positive welfare weights. -/
theorem comparisonPartialMarginSearch_complete_of_positive_real_point
    {n m : ℕ} (v : Fin n → Fin m → ℚ) (anchor : Fin n) (R : ℚ)
    (partialSign : ComparisonEquationRow n m → Option Ordering)
    (α ξ : Fin n → ℝ)
    (hpositive : ∀ i, 0 < α i)
    (hsum : ∑ i : Fin n, α i = 1)
    (hanchor : ξ anchor = 0)
    (hbox : ∀ i, |ξ i| ≤ (R : ℝ))
    (hmatch : ∀ row sign, partialSign row = some sign →
      comparisonFaceSign v α ξ row = sign) :
    ∃ x : ComparisonMarginColumn n anchor → ℚ,
      comparisonPartialMarginSearch v anchor R partialSign = some x := by
  obtain ⟨x, hx⟩ :=
    comparisonCommonMarginSearch_complete_of_positive_real_point
      v anchor R α ξ hpositive hsum hanchor hbox
  exact comparisonPartialMarginSearch_complete_of_fullSearch
    v anchor R partialSign (comparisonFaceSign v α ξ) hmatch x hx

end FairDivision.FE
