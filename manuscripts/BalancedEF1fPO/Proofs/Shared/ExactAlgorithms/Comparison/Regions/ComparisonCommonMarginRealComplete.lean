import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ComparisonCommonMarginComplete
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Rows.ComparisonBoxRows

/-!
# Real comparison faces are accepted by the exact FE margin oracle

Rational sign-region transfer preserves the normalized bounded face.
A positive rational floor supplies positive welfare weights, and the
finite-slack theorem supplies the common strict margin.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Every real comparison face meeting a rational positive-weight floor
and anchored potential box passes the exact common-margin search. -/
theorem comparisonCommonMarginSearch_complete_of_real_point {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (anchor : Fin n)
    (rho R : ℚ) (hrho : 0 < rho)
    (α ξ : Fin n → ℝ)
    (hfloor : ∀ i, (rho : ℝ) ≤ α i)
    (hsum : ∑ i : Fin n, α i = 1)
    (hanchor : ξ anchor = 0)
    (hbox : ∀ i, |ξ i| ≤ (R : ℝ)) :
    ∃ x : ComparisonMarginColumn n anchor → ℚ,
      comparisonCommonMarginSearch v anchor R
        (comparisonFaceSign v α ξ) = some x := by
  classical
  obtain ⟨β, ζ, hβfloor, hβsum, hζanchor, hζbox, hface⟩ :=
    exists_rational_boxed_comparison_face v anchor rho R α ξ
      hfloor hsum hanchor hbox
  let z : ComparisonEquationColumn n anchor → ℚ :=
    Sum.elim β (fun j => ζ j.1)
  have hβpos : ∀ i : Fin n, 0 < z (.inl i) := by
    intro i
    change 0 < β i
    exact lt_of_lt_of_le hrho (hβfloor i)
  have hβbox : ∀ i : Fin n,
      0 ≤ z (.inl i) ∧ z (.inl i) ≤ 1 := by
    intro i
    refine ⟨le_of_lt (hβpos i), ?_⟩
    change β i ≤ 1
    rw [← hβsum]
    exact Finset.single_le_sum
      (fun j _ => le_of_lt (hβpos j)) (Finset.mem_univ i)
  have hζbox' : ∀ j : {i : Fin n // i ≠ anchor},
      -R ≤ z (.inr j) ∧ z (.inr j) ≤ R := by
    intro j
    change -R ≤ ζ j.1 ∧ ζ j.1 ≤ R
    exact abs_le.mp (hζbox j.1)
  have hrealw : realWeightsOfComparisonPoint anchor z =
      (fun i => (β i : ℝ)) := rfl
  have hrealp : realPotentialsOfComparisonPoint anchor z =
      (fun i => (ζ i : ℝ)) := by
    funext i
    by_cases hi : i = anchor
    · subst i
      simp [realPotentialsOfComparisonPoint, comparisonPotential,
        hζanchor]
    · simp [realPotentialsOfComparisonPoint, comparisonPotential,
        z, hi, hζanchor]
  have hsign : ∀ row : ComparisonEquationRow n m,
      HoldsSign (comparisonFaceSign v α ξ row)
        ((∑ col : ComparisonEquationColumn n anchor,
          comparisonEquationMatrix v anchor row col * z col : ℚ) : ℝ) := by
    intro row
    have hs := holdsSign_comparisonEquationRow_real v anchor
      (fun i => (β i : ℝ)) (fun i => (ζ i : ℝ)) row
    rw [comparisonEquationRow_real_eval] at hs
    rw [rationalComparisonRow_eval]
    rw [hrealw, hrealp]
    rw [hface]
    exact hs
  have hzsum : (∑ i : Fin n, z (.inl i)) = 1 := hβsum
  exact comparisonCommonMarginSearch_complete_of_rational_point
    v anchor R (comparisonFaceSign v α ξ) z
    hβpos hβbox hzsum hζbox' hsign

end FairDivision.FE
