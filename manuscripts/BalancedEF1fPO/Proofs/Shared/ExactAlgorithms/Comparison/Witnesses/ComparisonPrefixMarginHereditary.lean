import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ComparisonPartialMarginMonotone
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.ComparisonPrefixMarginSearch

/-!
# Hereditary feasibility of the FE comparison-prefix oracle

The manuscript's incremental arrangement search extends only accepted
prefixes. Forgetting the last assigned comparison deletes LP constraints,
so a successful longer-prefix test entails a successful shorter-prefix test.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The first `k` comparison assignments of a longer prefix agree with its
`Fin.init` prefix. -/
theorem comparisonPrefixPartialSign_init_mono {n m : ℕ}
    (k : ℕ) (s : Fin (k + 1) → Ordering) :
    ∀ (row : ComparisonEquationRow n m) (sign : Ordering),
      comparisonPrefixPartialSign k (Fin.init s) row = some sign →
      comparisonPrefixPartialSign (k + 1) s row = some sign := by
  intro row sign hs
  letI : LinearOrder (ComparisonEquationRow n m) :=
    finiteEncodingLinearOrder _
  let j : Fin (Fintype.card (ComparisonEquationRow n m)) :=
    (weakRowEquiv (ComparisonEquationRow n m)).symm row
  by_cases hj : j.val < k
  · have hs' : (Fin.init s) ⟨j.val, hj⟩ = sign := by
      simpa [comparisonPrefixPartialSign, j, hj] using hs
    have hj' : j.val < k + 1 := by omega
    have htarget : comparisonPrefixPartialSign (k + 1) s row =
        some (s ⟨j.val, hj'⟩) := by
      simp [comparisonPrefixPartialSign, j, hj']
    rw [htarget]
    have hsame : s ⟨j.val, hj'⟩ = sign := by
      simpa [Fin.init] using hs'
    simp [hsame]
  · have hnone : comparisonPrefixPartialSign k (Fin.init s) row = none := by
      simp [comparisonPrefixPartialSign, j, hj]
    rw [hnone] at hs
    contradiction

/-- The exact FE prefix LP acceptance test is hereditary under dropping
the final comparison. -/
theorem comparisonPrefixMarginSearch_init_mono {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (anchor : Fin n) (R : ℚ)
    (k : ℕ) (s : Fin (k + 1) → Ordering)
    (x : ComparisonMarginColumn n anchor → ℚ)
    (hx : comparisonPrefixMarginSearch v anchor R (k + 1) s = some x) :
    ∃ y : ComparisonMarginColumn n anchor → ℚ,
      comparisonPrefixMarginSearch v anchor R k (Fin.init s) = some y := by
  exact comparisonPartialMarginSearch_mono v anchor R
    (comparisonPrefixPartialSign k (Fin.init s))
    (comparisonPrefixPartialSign (k + 1) s)
    (comparisonPrefixPartialSign_init_mono k s) x hx

end FairDivision.FE
