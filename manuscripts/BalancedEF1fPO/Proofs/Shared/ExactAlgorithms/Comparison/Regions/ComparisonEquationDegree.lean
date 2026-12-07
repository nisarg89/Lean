import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ComparisonEquationMatrix
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.DeterminantCoordinateDegree

/-!
# Individual valuation variables are linear in every comparison minor

For the FE few-ties perturbation, one valuation coordinate `zᵢg` occurs
only in weight column `αᵢ` of the pairwise equation matrix. Even when
several rows contain the coordinate, every determinant term uses that
column at most once. Thus every minor has coordinate degree at most one.
-/

set_option autoImplicit false

namespace FairDivision.FE

open Matrix MvPolynomial

private theorem degreeOf_X_le_one
    {n m : ℕ} (x b : Fin n × Fin m) :
    (MvPolynomial.X b : MvPolynomial (Fin n × Fin m) ℚ).degreeOf x ≤ 1 := by
  classical
  rw [MvPolynomial.degreeOf_X]
  split_ifs <;> omega

private theorem degreeOf_X_eq_zero_of_fst_ne
    {n m : ℕ} (x : Fin n × Fin m) (b : Fin n) (g : Fin m)
    (hb : b ≠ x.1) :
    (MvPolynomial.X (b, g) : MvPolynomial (Fin n × Fin m) ℚ).degreeOf x = 0 := by
  classical
  apply MvPolynomial.degreeOf_X_of_ne
  intro heq
  exact hb (congrArg Prod.fst heq).symm

private theorem degreeOf_if_X_le_one
    {n m : ℕ} (x : Fin n × Fin m) (b : Fin n) (g : Fin m)
    (p : Prop) [Decidable p] :
    (if p then (MvPolynomial.X (b, g) : MvPolynomial (Fin n × Fin m) ℚ)
      else 0).degreeOf x ≤ 1 := by
  split_ifs <;> simp [degreeOf_X_le_one]

private theorem degreeOf_if_X_zero_of_fst_ne
    {n m : ℕ} (x : Fin n × Fin m) (b : Fin n) (g : Fin m)
    (p : Prop) [Decidable p] (hb : b ≠ x.1) :
    (if p then (MvPolynomial.X (b, g) : MvPolynomial (Fin n × Fin m) ℚ)
      else 0).degreeOf x = 0 := by
  split_ifs <;> simp [degreeOf_X_eq_zero_of_fst_ne, hb]

/-- A variable has degree zero in each comparison entry outside its own
weight column. -/
theorem genericComparisonEquation_degreeOf_otherColumn
    {n m : ℕ} (anchor : Fin n) (x : Fin n × Fin m)
    (row : ComparisonEquationRow n m)
    (col : ComparisonEquationColumn n anchor)
    (hcol : col ≠ Sum.inl x.1) :
    ((genericComparisonEquationMatrix n m anchor) row col).degreeOf x = 0 := by
  classical
  rcases col with a | a
  · have ha : a ≠ x.1 := by
      intro h
      exact hcol (by simp [h])
    let p : MvPolynomial (Fin n × Fin m) ℚ :=
      if a = row.2.1.1 then MvPolynomial.X (row.2.1.1, row.1) else 0
    let q : MvPolynomial (Fin n × Fin m) ℚ :=
      if a = row.2.1.2 then MvPolynomial.X (row.2.1.2, row.1) else 0
    have hp : p.degreeOf x = 0 := by
      unfold p
      by_cases h : a = row.2.1.1
      · exact degreeOf_if_X_zero_of_fst_ne x _ _ _ (by simpa [h] using ha)
      · simp [h]
    have hq : q.degreeOf x = 0 := by
      unfold q
      by_cases h : a = row.2.1.2
      · exact degreeOf_if_X_zero_of_fst_ne x _ _ _ (by simpa [h] using ha)
      · simp [h]
    change (p - q).degreeOf x = 0
    exact Nat.eq_zero_of_le_zero
      ((MvPolynomial.degreeOf_sub_le x p q).trans (by simp [hp, hq]))
  · let p : MvPolynomial (Fin n × Fin m) ℚ :=
      if a.1 = row.2.1.2 then 1 else 0
    let q : MvPolynomial (Fin n × Fin m) ℚ :=
      if a.1 = row.2.1.1 then 1 else 0
    have hp : p.degreeOf x = 0 := by unfold p; split_ifs <;> simp
    have hq : q.degreeOf x = 0 := by unfold q; split_ifs <;> simp
    change (p - q).degreeOf x = 0
    exact Nat.eq_zero_of_le_zero
      ((MvPolynomial.degreeOf_sub_le x p q).trans (by simp [hp, hq]))

/-- In its own weight column, every entry is at most linear in the
valuation coordinate. -/
theorem genericComparisonEquation_degreeOf_ownColumn_le_one
    {n m : ℕ} (anchor : Fin n) (x : Fin n × Fin m)
    (row : ComparisonEquationRow n m) :
    ((genericComparisonEquationMatrix n m anchor) row (Sum.inl x.1)).degreeOf x ≤ 1 := by
  classical
  let p : MvPolynomial (Fin n × Fin m) ℚ :=
    if x.1 = row.2.1.1 then MvPolynomial.X (row.2.1.1, row.1) else 0
  let q : MvPolynomial (Fin n × Fin m) ℚ :=
    if x.1 = row.2.1.2 then MvPolynomial.X (row.2.1.2, row.1) else 0
  have hp : p.degreeOf x ≤ 1 := by
    exact degreeOf_if_X_le_one x _ _ _
  have hq : q.degreeOf x ≤ 1 := by
    exact degreeOf_if_X_le_one x _ _ _
  change (p - q).degreeOf x ≤ 1
  exact (MvPolynomial.degreeOf_sub_le x p q).trans (max_le hp hq)

/-- Every square minor of the generic FE comparison matrix is at most
linear in each valuation variable. This remains true for minors whose row
or column selector repeats an index, since those determinants vanish. -/
theorem genericComparisonEquationMinor_degreeOf_le_one
    {n m k : ℕ} (anchor : Fin n) (x : Fin n × Fin m)
    (rows : Fin k → ComparisonEquationRow n m)
    (cols : Fin k → ComparisonEquationColumn n anchor) :
    (((genericComparisonEquationMatrix n m anchor).submatrix rows cols).det).degreeOf x ≤ 1 := by
  classical
  let M := genericComparisonEquationMatrix n m anchor
  by_cases hinj : Function.Injective cols
  · by_cases hex : ∃ c : Fin k, cols c = Sum.inl x.1
    · obtain ⟨c, hc⟩ := hex
      apply degreeOf_det_le_one_of_one_column (M.submatrix rows cols) x c
      · intro r d hdc
        apply genericComparisonEquation_degreeOf_otherColumn anchor x (rows r) (cols d)
        intro hd
        apply hdc
        exact hinj (hd.trans hc.symm)
      · intro r
        simpa only [Matrix.submatrix_apply, hc] using
          genericComparisonEquation_degreeOf_ownColumn_le_one anchor x (rows r)
    · by_cases hk : 0 < k
      · let c : Fin k := ⟨0, hk⟩
        apply degreeOf_det_le_one_of_one_column (M.submatrix rows cols) x c
        · intro r d _
          apply genericComparisonEquation_degreeOf_otherColumn anchor x (rows r) (cols d)
          exact fun hd => hex ⟨d, hd⟩
        · intro r
          have hzero := genericComparisonEquation_degreeOf_otherColumn
            anchor x (rows r) (cols c) (fun hd => hex ⟨c, hd⟩)
          change (M (rows r) (cols c)).degreeOf x ≤ 1
          rw [hzero]
          exact Nat.zero_le 1
      · have hk0 : k = 0 := by omega
        subst k
        simp
  · have hdet := det_submatrix_eq_zero_of_not_injective_cols M rows cols hinj
    rw [hdet]
    simp

end FairDivision.FE
