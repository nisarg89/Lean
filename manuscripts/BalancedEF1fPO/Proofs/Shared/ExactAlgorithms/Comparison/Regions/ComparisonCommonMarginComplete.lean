import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ComparisonCommonMarginSound
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FinitePositiveCommonMargin

/-!
# Completeness of the FE common-margin comparison-face search

A rational point with positive normalized welfare weights and a fixed
comparison signature has finitely many positive slacks. Their minimum,
truncated at one, supplies the one margin variable in the manuscript's
strict-face LP. The exact boxed basis search therefore finds a point on
that face.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Positive slacks for the weights and strict comparison rows. An equality
row is assigned the harmless slack one. -/
def comparisonFaceGap {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (anchor : Fin n)
    (sign : ComparisonEquationRow n m → Ordering)
    (z : ComparisonEquationColumn n anchor → ℚ) :
    (Fin n ⊕ ComparisonEquationRow n m) → ℚ
  | .inl i => z (.inl i)
  | .inr row =>
      let value := ∑ col : ComparisonEquationColumn n anchor,
        comparisonEquationMatrix v anchor row col * z col
      match sign row with
      | .lt => -value
      | .eq => 1
      | .gt => value

/-- Every slack in a rational point realizing a prescribed comparison
signature is strictly positive. -/
theorem comparisonFaceGap_pos {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (anchor : Fin n)
    (sign : ComparisonEquationRow n m → Ordering)
    (z : ComparisonEquationColumn n anchor → ℚ)
    (hweight : ∀ i : Fin n, 0 < z (.inl i))
    (hsign : ∀ row : ComparisonEquationRow n m,
      HoldsSign (sign row)
        ((∑ col : ComparisonEquationColumn n anchor,
          comparisonEquationMatrix v anchor row col * z col : ℚ) : ℝ)) :
    ∀ key, 0 < comparisonFaceGap v anchor sign z key := by
  intro key
  rcases key with i | row
  · exact hweight i
  · cases hs : sign row with
    | lt =>
        have h := hsign row
        rw [hs] at h
        change ((∑ col : ComparisonEquationColumn n anchor,
          comparisonEquationMatrix v anchor row col * z col : ℚ) : ℝ) < 0 at h
        have hq : (∑ col : ComparisonEquationColumn n anchor,
          comparisonEquationMatrix v anchor row col * z col : ℚ) < 0 := by
          exact_mod_cast h
        simpa [comparisonFaceGap, hs] using (neg_pos.mpr hq)
    | eq => simp [comparisonFaceGap, hs]
    | gt =>
        have h := hsign row
        rw [hs] at h
        change 0 < ((∑ col : ComparisonEquationColumn n anchor,
          comparisonEquationMatrix v anchor row col * z col : ℚ) : ℝ) at h
        have hq : 0 < (∑ col : ComparisonEquationColumn n anchor,
          comparisonEquationMatrix v anchor row col * z col : ℚ) := by
          exact_mod_cast h
        simpa [comparisonFaceGap, hs] using hq

/-- The comparison rows of the common-margin LP, with the margin exposed
as the same rational score difference used in the face signature. -/
private theorem comparisonMargin_pair_row_eval {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (anchor : Fin n)
    (sign : ComparisonEquationRow n m → Ordering)
    (x : ComparisonMarginColumn n anchor → ℚ)
    (row : ComparisonEquationRow n m) (flag : Bool) :
    (∑ col, comparisonMarginMatrix v anchor sign (.inr (row, flag)) col * x col) =
      if flag then
        if sign row = .eq then -comparisonMarginRowValue v anchor x row else 0
      else
        (if sign row = .lt then -comparisonMarginRowValue v anchor x row
          else comparisonMarginRowValue v anchor x row) -
        (if sign row = .eq then 0 else comparisonMarginValue x) := by
  classical
  cases flag <;> cases hs : sign row <;>
    simp [comparisonMarginMatrix, comparisonMarginRowValue,
      comparisonMarginPoint, comparisonMarginValue, hs,
      Fintype.sum_sum_type, Finset.sum_neg_distrib] <;> ring

/-- A rational normalized bounded comparison point has a strictly
positive common-margin LP witness and is found by exact basis search. -/
theorem exists_comparisonMarginPoint_of_rational_point {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (anchor : Fin n)
    (R : ℚ) (sign : ComparisonEquationRow n m → Ordering)
    (z : ComparisonEquationColumn n anchor → ℚ)
    (hweight : ∀ i : Fin n, 0 < z (.inl i))
    (hweightBox : ∀ i : Fin n, 0 ≤ z (.inl i) ∧ z (.inl i) ≤ 1)
    (hsum : (∑ i : Fin n, z (.inl i)) = 1)
    (hpotentialBox : ∀ j : {i : Fin n // i ≠ anchor},
      -R ≤ z (.inr j) ∧ z (.inr j) ≤ R)
    (hsign : ∀ row : ComparisonEquationRow n m,
      HoldsSign (sign row)
        ((∑ col : ComparisonEquationColumn n anchor,
          comparisonEquationMatrix v anchor row col * z col : ℚ) : ℝ)) :
    ∃ x : ComparisonMarginColumn n anchor → ℚ,
      comparisonMarginPoint x = z ∧
      (∀ row : ComparisonMarginRow n m,
        comparisonMarginRhs row ≤
          ∑ col, comparisonMarginMatrix v anchor sign row col * x col) ∧
      (∀ col : ComparisonMarginColumn n anchor,
        comparisonMarginLower anchor R col ≤ x col ∧
        x col ≤ comparisonMarginUpper anchor R col) ∧
      0 < comparisonMarginValue x := by
  classical
  letI : LinearOrder (ComparisonMarginRow n m) := finiteEncodingLinearOrder _
  letI : LinearOrder (ComparisonMarginColumn n anchor) := finiteEncodingLinearOrder _
  letI : Nonempty (Fin n ⊕ ComparisonEquationRow n m) := ⟨.inl anchor⟩
  obtain ⟨t, ht, ht1, hgap⟩ :=
    exists_finite_positive_common_margin
      (comparisonFaceGap v anchor sign z)
      (comparisonFaceGap_pos v anchor sign z hweight hsign)
  let x : ComparisonMarginColumn n anchor → ℚ := Sum.elim z (fun _ => t)
  have hpoint : comparisonMarginPoint x = z := rfl
  have hmargin : comparisonMarginValue x = t := rfl
  have hbox : ∀ col : ComparisonMarginColumn n anchor,
      comparisonMarginLower anchor R col ≤ x col ∧
      x col ≤ comparisonMarginUpper anchor R col := by
    intro col
    rcases col with col | u
    · rcases col with i | j
      · simpa [comparisonMarginLower, comparisonMarginUpper, x] using hweightBox i
      · simpa [comparisonMarginLower, comparisonMarginUpper, x] using hpotentialBox j
    · simpa [comparisonMarginLower, comparisonMarginUpper, x] using
        (show (0 : ℚ) ≤ t ∧ t ≤ 1 from ⟨le_of_lt ht, ht1⟩)
  have hrows : ∀ row : ComparisonMarginRow n m,
      comparisonMarginRhs row ≤
        ∑ col, comparisonMarginMatrix v anchor sign row col * x col := by
    intro row
    rcases row with row | ⟨row, flag⟩
    · rcases row with i | flag
      · rw [comparisonMargin_weight_row_eval]
        have hi := hgap (.inl i)
        change 0 ≤ x (.inl (.inl i)) - comparisonMarginValue x
        simp only [comparisonFaceGap, hmargin] at hi
        change t ≤ z (.inl i) at hi
        simpa [x, hmargin] using sub_nonneg.mpr hi
      · rw [comparisonMargin_sum_row_eval]
        cases flag <;> simp [comparisonMarginRhs, x, hsum]
    · rw [comparisonMargin_pair_row_eval]
      cases hs : sign row <;> cases flag
      · have hi := hgap (.inr row)
        simp only [comparisonFaceGap, hs] at hi
        change t ≤ -(∑ col : ComparisonEquationColumn n anchor,
          comparisonEquationMatrix v anchor row col * z col) at hi
        simp only [Fintype.sum_sum_type] at hi
        simp [comparisonMarginRhs, hs, hpoint, hmargin,
          comparisonMarginRowValue]
        linarith
      · simp [comparisonMarginRhs, hs]
      · have hi := hsign row
        rw [hs] at hi
        change ((∑ col : ComparisonEquationColumn n anchor,
          comparisonEquationMatrix v anchor row col * z col : ℚ) : ℝ) = 0 at hi
        have hiq : (∑ col : ComparisonEquationColumn n anchor,
          comparisonEquationMatrix v anchor row col * z col : ℚ) = 0 := by
          exact_mod_cast hi
        simp [comparisonMarginRhs, hs, hpoint, comparisonMarginRowValue, hiq]
      · have hi := hsign row
        rw [hs] at hi
        change ((∑ col : ComparisonEquationColumn n anchor,
          comparisonEquationMatrix v anchor row col * z col : ℚ) : ℝ) = 0 at hi
        have hiq : (∑ col : ComparisonEquationColumn n anchor,
          comparisonEquationMatrix v anchor row col * z col : ℚ) = 0 := by
          exact_mod_cast hi
        simp [comparisonMarginRhs, hs, hpoint, comparisonMarginRowValue, hiq]
      · have hi := hgap (.inr row)
        simp only [comparisonFaceGap, hs] at hi
        change t ≤ (∑ col : ComparisonEquationColumn n anchor,
          comparisonEquationMatrix v anchor row col * z col) at hi
        simp only [Fintype.sum_sum_type] at hi
        simp [comparisonMarginRhs, hs, hpoint, hmargin, comparisonMarginRowValue]
        linarith
      · simp [comparisonMarginRhs, hs]
  exact ⟨x, hpoint, hrows, hbox, by simpa [hmargin] using ht⟩

/-- A rational normalized bounded comparison point has a strictly
positive common-margin LP witness and is found by exact basis search. -/
theorem comparisonCommonMarginSearch_complete_of_rational_point {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (anchor : Fin n)
    (R : ℚ) (sign : ComparisonEquationRow n m → Ordering)
    (z : ComparisonEquationColumn n anchor → ℚ)
    (hweight : ∀ i : Fin n, 0 < z (.inl i))
    (hweightBox : ∀ i : Fin n, 0 ≤ z (.inl i) ∧ z (.inl i) ≤ 1)
    (hsum : (∑ i : Fin n, z (.inl i)) = 1)
    (hpotentialBox : ∀ j : {i : Fin n // i ≠ anchor},
      -R ≤ z (.inr j) ∧ z (.inr j) ≤ R)
    (hsign : ∀ row : ComparisonEquationRow n m,
      HoldsSign (sign row)
        ((∑ col : ComparisonEquationColumn n anchor,
          comparisonEquationMatrix v anchor row col * z col : ℚ) : ℝ)) :
    ∃ x : ComparisonMarginColumn n anchor → ℚ,
      comparisonCommonMarginSearch v anchor R sign = some x  := by
  classical
  letI : LinearOrder (ComparisonMarginRow n m) := finiteEncodingLinearOrder _
  letI : LinearOrder (ComparisonMarginColumn n anchor) := finiteEncodingLinearOrder _
  obtain ⟨x, _, hrows, hbox, ht⟩ :=
    exists_comparisonMarginPoint_of_rational_point v anchor R sign z
      hweight hweightBox hsum hpotentialBox hsign
  obtain ⟨y, hy, _, _, _⟩ :=
    boxedFinitePositiveMarginSearch_complete
      (comparisonMarginMatrix v anchor sign) comparisonMarginRhs
      (comparisonMarginLower anchor R) (comparisonMarginUpper anchor R)
      (.inr ()) (by rfl) x hrows hbox ht
  exact ⟨y, hy⟩

end FairDivision.FE
