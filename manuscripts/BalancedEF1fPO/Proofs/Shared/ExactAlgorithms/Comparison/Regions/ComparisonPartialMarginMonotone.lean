import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ComparisonPartialMarginSound

/-!
# Removing assigned FE comparison signs preserves LP feasibility

The manuscript's incremental face search requires hereditary feasibility:
any feasible longer sign prefix remains feasible after its last comparison is
forgotten. This generic lemma proves the property once for all partial sign
assignments, using the exact rational LP search rather than a real-point
compactness argument.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A successful partial-sign search remains successful when some assigned
comparison signs are forgotten. -/
theorem comparisonPartialMarginSearch_mono
    {n m : ℕ} (v : Fin n → Fin m → ℚ) (anchor : Fin n) (R : ℚ)
    (small large : ComparisonEquationRow n m → Option Ordering)
    (hsub : ∀ row sign, small row = some sign → large row = some sign)
    (x : ComparisonMarginColumn n anchor → ℚ)
    (hx : comparisonPartialMarginSearch v anchor R large = some x) :
    ∃ y : ComparisonMarginColumn n anchor → ℚ,
      comparisonPartialMarginSearch v anchor R small = some y := by
  letI : LinearOrder (ComparisonMarginRow n m) :=
    finiteEncodingLinearOrder _
  letI : LinearOrder (ComparisonMarginColumn n anchor) :=
    finiteEncodingLinearOrder _
  have hx' : boxedFinitePositiveMarginSearch
      (comparisonPartialMarginMatrix v anchor large) comparisonMarginRhs
      (comparisonMarginLower anchor R) (comparisonMarginUpper anchor R)
      (.inr ()) = some x := hx
  obtain ⟨hrows, hbox, ht⟩ :=
    boxedFinitePositiveMarginSearch_sound
      (comparisonPartialMarginMatrix v anchor large) comparisonMarginRhs
      (comparisonMarginLower anchor R) (comparisonMarginUpper anchor R)
      (.inr ()) (by rfl) x hx'
  have hsmall : ∀ row : ComparisonMarginRow n m,
      comparisonMarginRhs row ≤
        ∑ col, comparisonPartialMarginMatrix v anchor small row col * x col := by
    intro row
    rcases row with base | ⟨pair, flag⟩
    · have hsum :
          (∑ col, comparisonPartialMarginMatrix v anchor small
            (.inl base) col * x col) =
          ∑ col, comparisonPartialMarginMatrix v anchor large
            (.inl base) col * x col := by
        apply Finset.sum_congr rfl
        intro col _
        congr 1
      rw [hsum]
      exact hrows (.inl base)
    · cases hs : small pair with
      | none =>
          simp [comparisonPartialMarginMatrix, hs, comparisonMarginRhs]
      | some sign =>
          have hl := hsub pair sign hs
          have hsum :
              (∑ col, comparisonPartialMarginMatrix v anchor small
                (.inr (pair, flag)) col * x col) =
              ∑ col, comparisonPartialMarginMatrix v anchor large
                (.inr (pair, flag)) col * x col := by
            apply Finset.sum_congr rfl
            intro col _
            congr 1
            rw [comparisonPartialMarginMatrix_some v anchor small
              pair flag sign hs col,
              comparisonPartialMarginMatrix_some v anchor large
                pair flag sign hl col]
          rw [hsum]
          exact hrows (.inr (pair, flag))
  obtain ⟨y, hy, _, _, _⟩ :=
    boxedFinitePositiveMarginSearch_complete
      (comparisonPartialMarginMatrix v anchor small) comparisonMarginRhs
      (comparisonMarginLower anchor R) (comparisonMarginUpper anchor R)
      (.inr ()) (by rfl) x hsmall hbox ht
  exact ⟨y, hy⟩

end FairDivision.FE
