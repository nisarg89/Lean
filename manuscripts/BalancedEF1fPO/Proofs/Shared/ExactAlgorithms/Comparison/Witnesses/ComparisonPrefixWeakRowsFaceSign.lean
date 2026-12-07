import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ComparisonPartialMarginSound
import Mathlib.Tactic

/-!
# Assigned comparison signs from weak rows and positive margin

This factors the algebraic part of face-search soundness away from
any particular Cramer or LP solver. An exact Lax optimal primal point
can supply the weak rows and positive margin directly.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Strict common margin turns the two weak sign rows into the exact
rational comparison sign. -/
theorem comparisonPartialWeakRows_holdSign
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n)
    (partialSign : ComparisonEquationRow n m → Option Ordering)
    (x : ComparisonMarginColumn n anchor → ℚ)
    (hrows : ∀ row : ComparisonMarginRow n m,
      comparisonMarginRhs row ≤
        ∑ col : ComparisonMarginColumn n anchor,
          comparisonPartialMarginMatrix w anchor partialSign
            row col * x col)
    (ht : 0 < x (.inr ()))
    (row : ComparisonEquationRow n m) (sign : Ordering)
    (hs : partialSign row = some sign) :
    HoldsSign sign
      ((comparisonMarginRowValue w anchor x row : ℚ) : ℝ) := by
  have hfirst := hrows (.inr (row, false))
  have hsecond := hrows (.inr (row, true))
  have hfirst' : (0 : ℚ) ≤
      ∑ col, comparisonMarginMatrix w anchor (fun _ => sign)
        (.inr (row, false)) col * x col := by
    simpa [comparisonPartialMarginMatrix, hs,
      comparisonMarginRhs] using hfirst
  have hsecond' : (0 : ℚ) ≤
      ∑ col, comparisonMarginMatrix w anchor (fun _ => sign)
        (.inr (row, true)) col * x col := by
    simpa [comparisonPartialMarginMatrix, hs,
      comparisonMarginRhs] using hsecond
  cases sign with
  | lt =>
      have hneg : comparisonMarginRowValue w anchor x row < 0 := by
        simp [comparisonMarginMatrix, comparisonMarginRowValue,
          comparisonMarginPoint, comparisonMarginValue,
          Fintype.sum_sum_type, Finset.sum_neg_distrib] at hfirst'
        simp only [comparisonMarginRowValue, comparisonMarginPoint,
          Fintype.sum_sum_type]
        linarith
      change ((comparisonMarginRowValue w anchor x row : ℚ) : ℝ) < 0
      exact_mod_cast hneg
  | eq =>
      have hzero : comparisonMarginRowValue w anchor x row = 0 := by
        simp [comparisonMarginMatrix, comparisonMarginRowValue,
          comparisonMarginPoint, comparisonMarginValue,
          Fintype.sum_sum_type, Finset.sum_neg_distrib] at hfirst' hsecond'
        simp only [comparisonMarginRowValue, comparisonMarginPoint,
          Fintype.sum_sum_type]
        linarith
      change ((comparisonMarginRowValue w anchor x row : ℚ) : ℝ) = 0
      exact_mod_cast hzero
  | gt =>
      have hpos : 0 < comparisonMarginRowValue w anchor x row := by
        simp [comparisonMarginMatrix, comparisonMarginRowValue,
          comparisonMarginPoint, comparisonMarginValue,
          Fintype.sum_sum_type, Finset.sum_neg_distrib] at hfirst'
        simp only [comparisonMarginRowValue, comparisonMarginPoint,
          Fintype.sum_sum_type]
        linarith
      change 0 < ((comparisonMarginRowValue w anchor x row : ℚ) : ℝ)
      exact_mod_cast hpos

/-- The sign of each assigned row agrees with the real adjusted-score
comparison at the exact rational LP point. -/
theorem comparisonPartialWeakRows_assigned_faceSign
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n)
    (partialSign : ComparisonEquationRow n m → Option Ordering)
    (x : ComparisonMarginColumn n anchor → ℚ)
    (hrows : ∀ row : ComparisonMarginRow n m,
      comparisonMarginRhs row ≤
        ∑ col : ComparisonMarginColumn n anchor,
          comparisonPartialMarginMatrix w anchor partialSign
            row col * x col)
    (ht : 0 < x (.inr ()))
    (row : ComparisonEquationRow n m) (sign : Ordering)
    (hs : partialSign row = some sign) :
    comparisonFaceSign w
      (realWeightsOfComparisonPoint anchor (comparisonMarginPoint x))
      (realPotentialsOfComparisonPoint anchor (comparisonMarginPoint x)) row =
        sign := by
  have hsign :=
    comparisonPartialWeakRows_holdSign
      w anchor partialSign x hrows ht row sign hs
  change HoldsSign sign
    (((∑ col : ComparisonEquationColumn n anchor,
      comparisonEquationMatrix w anchor row col *
        comparisonMarginPoint x col : ℚ) : ℝ)) at hsign
  rw [rationalComparisonRow_eval] at hsign
  let a := realWeightsOfComparisonPoint anchor (comparisonMarginPoint x)
    row.2.1.1 * (w row.2.1.1 row.1 : ℝ) -
    realPotentialsOfComparisonPoint anchor (comparisonMarginPoint x) row.2.1.1
  let b := realWeightsOfComparisonPoint anchor (comparisonMarginPoint x)
    row.2.1.2 * (w row.2.1.2 row.1 : ℝ) -
    realPotentialsOfComparisonPoint anchor (comparisonMarginPoint x) row.2.1.2
  exact compare_eq_of_holdsSign_sub sign a b hsign

end FairDivision.FE
