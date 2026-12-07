import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ComparisonCommonMarginRealComplete

/-!
# FE face-oracle completeness from positive real weights

The manuscript's divisible face search asks for `αᵢ > 0`, without a
fixed positive floor. Finiteness gives a positive smallest real weight;
rational density provides a positive rational floor below it. The
compiled real-face completeness theorem then applies.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The exact common-margin oracle accepts every normalized bounded real
comparison face with strictly positive welfare weights. -/
theorem comparisonCommonMarginSearch_complete_of_positive_real_point
    {n m : ℕ} (v : Fin n → Fin m → ℚ) (anchor : Fin n)
    (R : ℚ) (α ξ : Fin n → ℝ)
    (hpositive : ∀ i, 0 < α i)
    (hsum : ∑ i : Fin n, α i = 1)
    (hanchor : ξ anchor = 0)
    (hbox : ∀ i, |ξ i| ≤ (R : ℝ)) :
    ∃ x : ComparisonMarginColumn n anchor → ℚ,
      comparisonCommonMarginSearch v anchor R
        (comparisonFaceSign v α ξ) = some x := by
  classical
  obtain ⟨i₀, _, hmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin n)) α
      ⟨anchor, Finset.mem_univ anchor⟩
  obtain ⟨rho, hzero, hsmall⟩ := exists_rat_btwn (hpositive i₀)
  have hrho : (0 : ℚ) < rho := by exact_mod_cast hzero
  have hfloor : ∀ i, (rho : ℝ) ≤ α i := by
    intro i
    exact le_of_lt (hsmall.trans_le (hmin i (Finset.mem_univ i)))
  exact comparisonCommonMarginSearch_complete_of_real_point
    v anchor rho R hrho α ξ hfloor hsum hanchor hbox

end FairDivision.FE
