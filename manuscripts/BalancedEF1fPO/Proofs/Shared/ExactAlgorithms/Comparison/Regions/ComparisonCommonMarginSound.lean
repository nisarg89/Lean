import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ComparisonCommonMarginRows
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ComparisonFaceLinearization

/-!
# Soundness of the FE common-margin comparison-face LP

The two rows for each comparison encode its exact ternary sign. When the
common margin is positive, `.lt` and `.gt` are strict and `.eq` is exact.
The same margin enforces strictly positive welfare weights.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The rational anchored comparison coordinates of a common-margin point. -/
def comparisonMarginPoint {n : ℕ} {anchor : Fin n}
    (x : ComparisonMarginColumn n anchor → ℚ) :
    ComparisonEquationColumn n anchor → ℚ :=
  fun col => x (Sum.inl col)

/-- The common margin coordinate. -/
def comparisonMarginValue {n : ℕ} {anchor : Fin n}
    (x : ComparisonMarginColumn n anchor → ℚ) : ℚ :=
  x (Sum.inr ())

/-- The rational value of one anchored pairwise score difference. -/
def comparisonMarginRowValue {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (anchor : Fin n)
    (x : ComparisonMarginColumn n anchor → ℚ)
    (row : ComparisonEquationRow n m) : ℚ :=
  ∑ col : ComparisonEquationColumn n anchor,
    comparisonEquationMatrix v anchor row col *
      comparisonMarginPoint x col

/-- The weight-positivity row evaluates to `αᵢ-t`. -/
theorem comparisonMargin_weight_row_eval {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (anchor : Fin n)
    (sign : ComparisonEquationRow n m → Ordering)
    (x : ComparisonMarginColumn n anchor → ℚ) (i : Fin n) :
    (∑ col, comparisonMarginMatrix v anchor sign
      (.inl (.inl i)) col * x col) =
      x (.inl (.inl i)) - comparisonMarginValue x := by
  classical
  simp [comparisonMarginMatrix, comparisonMarginValue,
    Fintype.sum_sum_type, Fintype.sum_ite_eq', eq_comm,
    sub_eq_add_neg]

/-- The weight-sum rows evaluate to `∑α` and `-∑α`. -/
theorem comparisonMargin_sum_row_eval {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (anchor : Fin n)
    (sign : ComparisonEquationRow n m → Ordering)
    (x : ComparisonMarginColumn n anchor → ℚ) (flag : Bool) :
    (∑ col, comparisonMarginMatrix v anchor sign
      (.inl (.inr flag)) col * x col) =
      if flag then -(∑ i : Fin n, x (.inl (.inl i)))
      else ∑ i : Fin n, x (.inl (.inl i)) := by
  classical
  cases flag <;>
    simp [comparisonMarginMatrix, Fintype.sum_sum_type,
      Finset.sum_neg_distrib]

/-- A feasible common-margin point with positive margin realizes every
prescribed comparison sign. -/
theorem comparisonMargin_pair_row_sign {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (anchor : Fin n)
    (sign : ComparisonEquationRow n m → Ordering)
    (x : ComparisonMarginColumn n anchor → ℚ)
    (row : ComparisonEquationRow n m)
    (hfirst : (0 : ℚ) ≤ ∑ col,
      comparisonMarginMatrix v anchor sign (.inr (row, false)) col * x col)
    (hsecond : (0 : ℚ) ≤ ∑ col,
      comparisonMarginMatrix v anchor sign (.inr (row, true)) col * x col)
    (ht : 0 < comparisonMarginValue x) :
    HoldsSign (sign row)
        ((comparisonMarginRowValue v anchor x row : ℚ) : ℝ) := by
  classical
  change 0 < x (.inr ()) at ht
  cases hs : sign row with
  | lt =>
      have hneg : comparisonMarginRowValue v anchor x row < 0 := by
        simp [comparisonMarginMatrix, comparisonMarginRhs,
          comparisonMarginRowValue, comparisonMarginPoint,
          comparisonMarginValue, hs, Fintype.sum_sum_type,
          Finset.sum_neg_distrib] at hfirst
        simp only [comparisonMarginRowValue, comparisonMarginPoint,
          Fintype.sum_sum_type]
        linarith
      change ((comparisonMarginRowValue v anchor x row : ℚ) : ℝ) < 0
      exact_mod_cast hneg
  | eq =>
      have hzero : comparisonMarginRowValue v anchor x row = 0 := by
        simp [comparisonMarginMatrix, comparisonMarginRhs,
          comparisonMarginRowValue, comparisonMarginPoint,
          comparisonMarginValue, hs, Fintype.sum_sum_type,
          Finset.sum_neg_distrib] at hfirst hsecond
        simp only [comparisonMarginRowValue, comparisonMarginPoint,
          Fintype.sum_sum_type]
        linarith
      change ((comparisonMarginRowValue v anchor x row : ℚ) : ℝ) = 0
      exact_mod_cast hzero
  | gt =>
      have hpos : 0 < comparisonMarginRowValue v anchor x row := by
        simp [comparisonMarginMatrix, comparisonMarginRhs,
          comparisonMarginRowValue, comparisonMarginPoint,
          comparisonMarginValue, hs, Fintype.sum_sum_type,
          Finset.sum_neg_distrib] at hfirst
        simp only [comparisonMarginRowValue, comparisonMarginPoint,
          Fintype.sum_sum_type]
        linarith
      change 0 < ((comparisonMarginRowValue v anchor x row : ℚ) : ℝ)
      exact_mod_cast hpos

/-- A feasible common-margin point with positive margin realizes every
prescribed comparison sign. -/
theorem comparisonMargin_pair_rows_sign {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (anchor : Fin n)
    (sign : ComparisonEquationRow n m → Ordering)
    (x : ComparisonMarginColumn n anchor → ℚ)
    (hrows : ∀ (row : ComparisonEquationRow n m) (flag : Bool),
      (0 : ℚ) ≤ ∑ col,
        comparisonMarginMatrix v anchor sign (.inr (row, flag)) col * x col)
    (ht : 0 < comparisonMarginValue x) :
    ∀ row : ComparisonEquationRow n m,
      HoldsSign (sign row)
        ((comparisonMarginRowValue v anchor x row : ℚ) : ℝ) := by
  intro row
  exact comparisonMargin_pair_row_sign v anchor sign x row
    (hrows row false) (hrows row true) ht

/-- A feasible common-margin point with positive margin realizes every
prescribed comparison sign. -/
theorem comparisonMargin_rows_sign {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (anchor : Fin n)
    (sign : ComparisonEquationRow n m → Ordering)
    (x : ComparisonMarginColumn n anchor → ℚ)
    (hrows : ∀ row : ComparisonMarginRow n m,
      comparisonMarginRhs row ≤
        ∑ col, comparisonMarginMatrix v anchor sign row col * x col)
    (ht : 0 < comparisonMarginValue x) :
    ∀ row : ComparisonEquationRow n m,
      HoldsSign (sign row)
        ((comparisonMarginRowValue v anchor x row : ℚ) : ℝ) := by
  apply comparisonMargin_pair_rows_sign v anchor sign x ?_ ht
  intro row flag
  simpa [comparisonMarginRhs] using hrows (.inr (row, flag))

/-- The rational score-comparison signature of a positive-margin solution
is exactly the prescribed face. -/
theorem comparisonMargin_solution_faceSign {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (anchor : Fin n)
    (sign : ComparisonEquationRow n m → Ordering)
    (x : ComparisonMarginColumn n anchor → ℚ)
    (hrows : ∀ row : ComparisonMarginRow n m,
      comparisonMarginRhs row ≤
        ∑ col, comparisonMarginMatrix v anchor sign row col * x col)
    (ht : 0 < comparisonMarginValue x) :
    comparisonFaceSign v
      (realWeightsOfComparisonPoint anchor (comparisonMarginPoint x))
      (realPotentialsOfComparisonPoint anchor (comparisonMarginPoint x)) =
        sign := by
  funext row
  have hs := comparisonMargin_rows_sign v anchor sign x hrows ht row
  change HoldsSign (sign row)
    (((∑ col : ComparisonEquationColumn n anchor,
      comparisonEquationMatrix v anchor row col *
        comparisonMarginPoint x col : ℚ) : ℝ)) at hs
  rw [rationalComparisonRow_eval] at hs
  let a := realWeightsOfComparisonPoint anchor (comparisonMarginPoint x)
    row.2.1.1 * (v row.2.1.1 row.1 : ℝ) -
    realPotentialsOfComparisonPoint anchor (comparisonMarginPoint x) row.2.1.1
  let b := realWeightsOfComparisonPoint anchor (comparisonMarginPoint x)
    row.2.1.2 * (v row.2.1.2 row.1 : ℝ) -
    realPotentialsOfComparisonPoint anchor (comparisonMarginPoint x) row.2.1.2
  have hcmp := compare_eq_of_holdsSign_sub (sign row) a b hs
  exact hcmp

/-- A successful common-margin search returns strictly positive normalized
weights, an anchored potential in the prescribed box, and exactly the
requested comparison face. -/
theorem comparisonCommonMarginSearch_sound {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (anchor : Fin n)
    (R : ℚ) (hR : 0 ≤ R)
    (sign : ComparisonEquationRow n m → Ordering)
    (x : ComparisonMarginColumn n anchor → ℚ)
    (hx : comparisonCommonMarginSearch v anchor R sign = some x) :
    (∀ i : Fin n, 0 < x (.inl (.inl i))) ∧
    (∑ i : Fin n, x (.inl (.inl i))) = 1 ∧
    (∀ i : Fin n,
      |comparisonPotential anchor (comparisonMarginPoint x) i| ≤ R) ∧
    comparisonFaceSign v
      (realWeightsOfComparisonPoint anchor (comparisonMarginPoint x))
      (realPotentialsOfComparisonPoint anchor (comparisonMarginPoint x)) =
        sign := by
  letI : LinearOrder (ComparisonMarginRow n m) :=
    finiteEncodingLinearOrder _
  letI : LinearOrder (ComparisonMarginColumn n anchor) :=
    finiteEncodingLinearOrder _
  have hx' : boxedFinitePositiveMarginSearch
      (comparisonMarginMatrix v anchor sign) comparisonMarginRhs
      (comparisonMarginLower anchor R) (comparisonMarginUpper anchor R)
      (.inr ()) = some x := hx
  obtain ⟨hrows, hbox, ht⟩ :=
    boxedFinitePositiveMarginSearch_sound
      (comparisonMarginMatrix v anchor sign) comparisonMarginRhs
      (comparisonMarginLower anchor R) (comparisonMarginUpper anchor R)
      (.inr ()) (by rfl) x hx'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    have hi := hrows (.inl (.inl i))
    rw [comparisonMargin_weight_row_eval] at hi
    change 0 ≤ x (.inl (.inl i)) - x (.inr ()) at hi
    linarith
  · have hlo := hrows (.inl (.inr false))
    have hhi := hrows (.inl (.inr true))
    rw [comparisonMargin_sum_row_eval] at hlo hhi
    simp [comparisonMarginRhs] at hlo hhi
    linarith
  · intro i
    by_cases hi : i = anchor
    · subst i
      simp [comparisonPotential, hR]
    · let j : {k : Fin n // k ≠ anchor} := ⟨i, hi⟩
      have hj := hbox (.inl (.inr j))
      have hz : comparisonPotential anchor (comparisonMarginPoint x) i =
          x (.inl (.inr j)) := by
        simp [comparisonPotential, comparisonMarginPoint, hi, j]
      rw [hz]
      simpa [comparisonMarginLower, comparisonMarginUpper] using
        (abs_le.mpr hj)
  · exact comparisonMargin_solution_faceSign v anchor sign x hrows ht

end FairDivision.FE
