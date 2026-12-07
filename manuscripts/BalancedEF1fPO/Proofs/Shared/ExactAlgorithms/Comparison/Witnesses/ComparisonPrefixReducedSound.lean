import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ComparisonPartialMarginSound
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.ComparisonPrefixReducedMarginSearch
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixFaceComplete

/-!
# FE sign soundness for the reduced Cramer solver

The reduced solver uses the same weak rows, box bounds, and positive
margin coordinate as the full solver. Its exact rational witness can
differ from the full solver's witness; both still realize every
assigned comparison sign. This is the required support-invariance
bridge for the physical small-omission face traversal.


-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Generic partial-sign wrapper for the reduced positive-margin solver. -/
def comparisonPartialReducedMarginSearch {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (anchor : Fin n) (R : ℚ)
    (partialSign : ComparisonEquationRow n m → Option Ordering) :
    Option (ComparisonMarginColumn n anchor → ℚ) := by
  letI : LinearOrder (ComparisonMarginRow n m) :=
    finiteEncodingLinearOrder _
  letI : LinearOrder (ComparisonMarginColumn n anchor) :=
    finiteEncodingLinearOrder _
  exact boxedFiniteReducedPositiveMarginSearch
    (comparisonPartialMarginMatrix v anchor partialSign)
    comparisonMarginRhs
    (comparisonMarginLower anchor R)
    (comparisonMarginUpper anchor R)
    (Sum.inr ())

/-- A successful partial-sign LP returns a bounded, normalized point whose
assigned comparison signs are exact. -/
theorem comparisonPartialReducedMarginSearch_sound
    {n m : ℕ} (v : Fin n → Fin m → ℚ) (anchor : Fin n) (R : ℚ)
    (partialSign : ComparisonEquationRow n m → Option Ordering)
    (x : ComparisonMarginColumn n anchor → ℚ)
    (hx : comparisonPartialReducedMarginSearch v anchor R partialSign = some x) :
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
  have hx' : boxedFiniteReducedPositiveMarginSearch
      (comparisonPartialMarginMatrix v anchor partialSign) comparisonMarginRhs
      (comparisonMarginLower anchor R) (comparisonMarginUpper anchor R)
      (.inr ()) = some x := hx
  obtain ⟨hrows, hbox, ht⟩ :=
    boxedFiniteReducedPositiveMarginSearch_sound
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
theorem comparisonPartialReducedMarginSearch_assigned_faceSign
    {n m : ℕ} (v : Fin n → Fin m → ℚ) (anchor : Fin n) (R : ℚ)
    (partialSign : ComparisonEquationRow n m → Option Ordering)
    (x : ComparisonMarginColumn n anchor → ℚ)
    (hx : comparisonPartialReducedMarginSearch v anchor R partialSign = some x)
    (row : ComparisonEquationRow n m) (sign : Ordering)
    (hs : partialSign row = some sign) :
    comparisonFaceSign v
      (realWeightsOfComparisonPoint anchor (comparisonMarginPoint x))
      (realPotentialsOfComparisonPoint anchor (comparisonMarginPoint x)) row =
        sign := by
  have hsign :=
    (comparisonPartialReducedMarginSearch_sound v anchor R partialSign x hx).2.2.2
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



/-- The reduced-Cramer prefix witness realizes each sign already
fixed by the physical face traversal. -/
theorem comparisonPrefixReducedMarginSearch_assigned_faceSign
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n) (R : ℚ)
    (k : ℕ) (s : Fin k → Ordering)
    (x : ComparisonMarginColumn n anchor → ℚ)
    (hx : comparisonPrefixReducedMarginSearch
      w anchor R k s = some x)
    (row : ComparisonEquationRow n m) (sign : Ordering)
    (hs : comparisonPrefixPartialSign k s row = some sign) :
    comparisonFaceSign w
      (realWeightsOfComparisonPoint anchor (comparisonMarginPoint x))
      (realPotentialsOfComparisonPoint anchor (comparisonMarginPoint x)) row =
        sign := by
  have hPartial :
      comparisonPartialReducedMarginSearch w anchor R
        (comparisonPrefixPartialSign k s) = some x := hx
  exact comparisonPartialReducedMarginSearch_assigned_faceSign
    w anchor R (comparisonPrefixPartialSign k s)
    x hPartial row sign hs

/-- Every row has the prescribed sign at a retained complete
reduced-Cramer witness. -/
theorem comparisonPrefixReducedMarginSearch_full_faceSign
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n) (R : ℚ)
    (s : Fin (Fintype.card (ComparisonEquationRow n m)) → Ordering)
    (x : ComparisonMarginColumn n anchor → ℚ)
    (hx : comparisonPrefixReducedMarginSearch w anchor R
      (Fintype.card (ComparisonEquationRow n m)) s = some x)
    (row : ComparisonEquationRow n m) :
    letI : LinearOrder (ComparisonEquationRow n m) :=
      finiteEncodingLinearOrder _
    comparisonFaceSign w
      (realWeightsOfComparisonPoint anchor (comparisonMarginPoint x))
      (realPotentialsOfComparisonPoint anchor (comparisonMarginPoint x)) row =
        s ((weakRowEquiv (ComparisonEquationRow n m)).symm row) := by
  letI : LinearOrder (ComparisonEquationRow n m) :=
    finiteEncodingLinearOrder _
  exact comparisonPrefixReducedMarginSearch_assigned_faceSign
    w anchor R _ s x hx row
    (s ((weakRowEquiv (ComparisonEquationRow n m)).symm row))
    (comparisonPrefixPartialSign_full s row)

end FairDivision.FE
