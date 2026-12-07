import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ComparisonPartialMarginRows
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ComparisonCommonMarginSound

/-!
# Soundness of the FE strict-margin prefix oracle

A successful exact LP search realizes every assigned comparison sign,
normalizes the welfare weights, and keeps them strictly positive. Unassigned
comparisons impose no sign condition.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A successful partial-sign LP returns a bounded, normalized point whose
assigned comparison signs are exact. -/
theorem comparisonPartialMarginSearch_sound
    {n m : ℕ} (v : Fin n → Fin m → ℚ) (anchor : Fin n) (R : ℚ)
    (partialSign : ComparisonEquationRow n m → Option Ordering)
    (x : ComparisonMarginColumn n anchor → ℚ)
    (hx : comparisonPartialMarginSearch v anchor R partialSign = some x) :
    (∀ i : Fin n, 0 < x (.inl (.inl i))) ∧
    (∑ i : Fin n, x (.inl (.inl i))) = 1 ∧
    (∀ col : ComparisonMarginColumn n anchor,
      comparisonMarginLower anchor R col ≤ x col ∧
        x col ≤ comparisonMarginUpper anchor R col) ∧
    (∀ row sign, partialSign row = some sign →
      HoldsSign sign
        ((comparisonMarginRowValue v anchor x row : ℚ) : ℝ)) := by
  letI : LinearOrder (ComparisonMarginRow n m) :=
    finiteEncodingLinearOrder _
  letI : LinearOrder (ComparisonMarginColumn n anchor) :=
    finiteEncodingLinearOrder _
  have hx' : boxedFinitePositiveMarginSearch
      (comparisonPartialMarginMatrix v anchor partialSign) comparisonMarginRhs
      (comparisonMarginLower anchor R) (comparisonMarginUpper anchor R)
      (.inr ()) = some x := hx
  obtain ⟨hrows, hbox, ht⟩ :=
    boxedFinitePositiveMarginSearch_sound
      (comparisonPartialMarginMatrix v anchor partialSign)
      comparisonMarginRhs
      (comparisonMarginLower anchor R) (comparisonMarginUpper anchor R)
      (.inr ()) (by rfl) x hx'
  refine ⟨?_, ?_, hbox, ?_⟩
  · intro i
    have hi := hrows (.inl (.inl i))
    have hi' : (0 : ℚ) ≤ x (.inl (.inl i)) -
        comparisonMarginValue x := by
      change comparisonMarginRhs (.inl (.inl i)) ≤
        ∑ col, comparisonMarginMatrix v anchor (fun _ => .eq)
          (.inl (.inl i)) col * x col at hi
      rw [comparisonMargin_weight_row_eval] at hi
      exact hi
    change 0 < x (.inr ()) at ht
    change (0 : ℚ) ≤ x (.inl (.inl i)) - x (.inr ()) at hi'
    linarith
  · have hlo := hrows (.inl (.inr false))
    have hhi := hrows (.inl (.inr true))
    have hlo' : (1 : ℚ) ≤
        ∑ i : Fin n, x (.inl (.inl i)) := by
      change comparisonMarginRhs (.inl (.inr false)) ≤
        ∑ col, comparisonMarginMatrix v anchor (fun _ => .eq)
          (.inl (.inr false)) col * x col at hlo
      rw [comparisonMargin_sum_row_eval] at hlo
      exact hlo
    have hhi' : (-1 : ℚ) ≤
        -(∑ i : Fin n, x (.inl (.inl i))) := by
      change comparisonMarginRhs (.inl (.inr true)) ≤
        ∑ col, comparisonMarginMatrix v anchor (fun _ => .eq)
          (.inl (.inr true)) col * x col at hhi
      rw [comparisonMargin_sum_row_eval] at hhi
      exact hhi
    linarith
  · intro row sign hs
    have hfirst := hrows (.inr (row, false))
    have hsecond := hrows (.inr (row, true))
    have hfirst' : (0 : ℚ) ≤
        ∑ col, comparisonMarginMatrix v anchor (fun _ => sign)
          (.inr (row, false)) col * x col := by
      simpa [comparisonPartialMarginMatrix, hs, comparisonMarginRhs] using hfirst
    have hsecond' : (0 : ℚ) ≤
        ∑ col, comparisonMarginMatrix v anchor (fun _ => sign)
          (.inr (row, true)) col * x col := by
      simpa [comparisonPartialMarginMatrix, hs, comparisonMarginRhs] using hsecond
    change 0 < x (.inr ()) at ht
    cases sign with
    | lt =>
        have hneg : comparisonMarginRowValue v anchor x row < 0 := by
          simp [comparisonMarginMatrix, comparisonMarginRowValue,
            comparisonMarginPoint, comparisonMarginValue,
            Fintype.sum_sum_type, Finset.sum_neg_distrib] at hfirst'
          simp only [comparisonMarginRowValue, comparisonMarginPoint,
            Fintype.sum_sum_type]
          linarith
        change ((comparisonMarginRowValue v anchor x row : ℚ) : ℝ) < 0
        exact_mod_cast hneg
    | eq =>
        have hzero : comparisonMarginRowValue v anchor x row = 0 := by
          simp [comparisonMarginMatrix, comparisonMarginRowValue,
            comparisonMarginPoint, comparisonMarginValue,
            Fintype.sum_sum_type, Finset.sum_neg_distrib] at hfirst' hsecond'
          simp only [comparisonMarginRowValue, comparisonMarginPoint,
            Fintype.sum_sum_type]
          linarith
        change ((comparisonMarginRowValue v anchor x row : ℚ) : ℝ) = 0
        exact_mod_cast hzero
    | gt =>
        have hpos : 0 < comparisonMarginRowValue v anchor x row := by
          simp [comparisonMarginMatrix, comparisonMarginRowValue,
            comparisonMarginPoint, comparisonMarginValue,
            Fintype.sum_sum_type, Finset.sum_neg_distrib] at hfirst'
          simp only [comparisonMarginRowValue, comparisonMarginPoint,
            Fintype.sum_sum_type]
          linarith
        change 0 < ((comparisonMarginRowValue v anchor x row : ℚ) : ℝ)
        exact_mod_cast hpos

/-- Every assigned prefix sign agrees with the actual real score comparison
of a successful partial-margin solution. -/
theorem comparisonPartialMarginSearch_assigned_faceSign
    {n m : ℕ} (v : Fin n → Fin m → ℚ) (anchor : Fin n) (R : ℚ)
    (partialSign : ComparisonEquationRow n m → Option Ordering)
    (x : ComparisonMarginColumn n anchor → ℚ)
    (hx : comparisonPartialMarginSearch v anchor R partialSign = some x)
    (row : ComparisonEquationRow n m) (sign : Ordering)
    (hs : partialSign row = some sign) :
    comparisonFaceSign v
      (realWeightsOfComparisonPoint anchor (comparisonMarginPoint x))
      (realPotentialsOfComparisonPoint anchor (comparisonMarginPoint x)) row =
        sign := by
  have hsign :=
    (comparisonPartialMarginSearch_sound v anchor R partialSign x hx).2.2.2
      row sign hs
  change HoldsSign sign
    (((∑ col : ComparisonEquationColumn n anchor,
      comparisonEquationMatrix v anchor row col *
        comparisonMarginPoint x col : ℚ) : ℝ)) at hsign
  rw [rationalComparisonRow_eval] at hsign
  let a := realWeightsOfComparisonPoint anchor (comparisonMarginPoint x)
    row.2.1.1 * (v row.2.1.1 row.1 : ℝ) -
    realPotentialsOfComparisonPoint anchor (comparisonMarginPoint x) row.2.1.1
  let b := realWeightsOfComparisonPoint anchor (comparisonMarginPoint x)
    row.2.1.2 * (v row.2.1.2 row.1 : ℝ) -
    realPotentialsOfComparisonPoint anchor (comparisonMarginPoint x) row.2.1.2
  exact compare_eq_of_holdsSign_sub sign a b hsign

end FairDivision.FE
