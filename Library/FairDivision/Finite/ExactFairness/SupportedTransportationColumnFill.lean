import FairDivision.Finite.ExactFairness.SupportedTransportationImbalance

/-!
# Filling missing columns without increasing row surplus

The missing column mass can be placed in rows in proportion to their
shortfalls. In the FE recovery argument, only zero-price goods have
missing columns at this stage, and those goods are adjacent to every
row. This is the rank-one formula from the manuscript's column-fill
step, stated for an arbitrary allowed relation.
-/

set_option autoImplicit false

namespace FairDivision.Finite

/-- Add each column deficit in proportion to the rows' shortfalls. The
positive-total-shortfall branch is used only with an explicit proof that
the denominator is positive. -/
noncomputable def fillMissingColumns {n : ℕ} (Y : Fin n → Fin n → ℝ)
    (i g : Fin n) : ℝ :=
  Y i g + rowShortfall Y i * columnShortfall Y g /
    (∑ j : Fin n, rowShortfall Y j)

/-- A column-stochastic matrix can be reached by filling all missing
columns on allowed edges. Total row surplus cannot increase. -/
theorem exists_columnFill_preserves_surplus {n : ℕ}
    (E : Fin n → Fin n → Prop) (Y : Fin n → Fin n → ℝ)
    (hYnonneg : ∀ i g, 0 ≤ Y i g)
    (hcol : ∀ g, (∑ i : Fin n, Y i g) ≤ 1)
    (hSupport : SupportedOn E Y)
    (hMissingAllowed : ∀ i g, 0 < columnShortfall Y g → E i g) :
    ∃ Z : Fin n → Fin n → ℝ,
      IsColumnStochastic Z ∧ SupportedOn E Z ∧
      (∀ i, rowSurplus Z i ≤ rowSurplus Y i) ∧
      (∀ i g, Y i g ≤ Z i g) ∧
      (∀ i g, columnShortfall Y g = 0 → Z i g = Y i g) ∧
      (∑ i : Fin n, ∑ g : Fin n, |Z i g - Y i g|) =
        ∑ g : Fin n, columnShortfall Y g := by
  classical
  let D : ℝ := ∑ i : Fin n, rowShortfall Y i
  let C : ℝ := ∑ g : Fin n, columnShortfall Y g
  have hc (g : Fin n) : 0 ≤ columnShortfall Y g := by
    unfold columnShortfall
    linarith [hcol g]
  have hC : 0 ≤ C := Finset.sum_nonneg (fun g _ => hc g)
  have hCD : C ≤ D := sum_columnShortfall_le_sum_rowShortfall Y
  have hDnonneg : 0 ≤ D :=
    Finset.sum_nonneg (fun i _ => rowShortfall_nonneg Y i)
  rcases lt_or_eq_of_le hDnonneg with hDpos | hDzero
  · let Z := fillMissingColumns Y
    have hcorr (i g : Fin n) :
        0 ≤ rowShortfall Y i * columnShortfall Y g / D :=
      div_nonneg (mul_nonneg (rowShortfall_nonneg Y i) (hc g))
        (le_of_lt hDpos)
    have hcolsum (g : Fin n) :
        (∑ i : Fin n, Z i g) = 1 := by
      calc
        (∑ i : Fin n, Z i g) =
            (∑ i : Fin n, Y i g) +
              ∑ i : Fin n,
                rowShortfall Y i * columnShortfall Y g / D := by
                  simp [Z, fillMissingColumns, D, Finset.sum_add_distrib]
        _ = (∑ i : Fin n, Y i g) +
              D * columnShortfall Y g / D := by
                rw [← Finset.sum_div, Finset.sum_mul]
        _ = 1 := by
          rw [mul_div_cancel_left₀ _ (ne_of_gt hDpos)]
          unfold columnShortfall
          ring
    have hrowsum (i : Fin n) :
        rowMass Z i = rowMass Y i + rowShortfall Y i * C / D := by
      unfold rowMass
      calc
        (∑ g : Fin n, Z i g) =
            (∑ g : Fin n, Y i g) +
              ∑ g : Fin n,
                rowShortfall Y i * columnShortfall Y g / D := by
                  simp [Z, fillMissingColumns, D, Finset.sum_add_distrib]
        _ = (∑ g : Fin n, Y i g) + rowShortfall Y i * C / D := by
          rw [← Finset.sum_div, Finset.mul_sum]
    have hrowcorr (i : Fin n) :
        rowShortfall Y i * C / D ≤ rowShortfall Y i := by
      apply (div_le_iff₀ hDpos).mpr
      exact mul_le_mul_of_nonneg_left hCD (rowShortfall_nonneg Y i)
    refine ⟨Z, ⟨?_, hcolsum⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro i g
      exact add_nonneg (hYnonneg i g) (hcorr i g)
    · intro i g hig
      by_cases hc' : columnShortfall Y g = 0
      · have heq : Z i g = Y i g := by
          simp [Z, fillMissingColumns, hc']
        exact hSupport i g (by simpa [heq] using hig)
      · exact hMissingAllowed i g (lt_of_le_of_ne (hc g) (Ne.symm hc'))
    · intro i
      by_cases hi : rowMass Y i ≤ 1
      · have hd : rowShortfall Y i = 1 - rowMass Y i := by
          unfold rowShortfall
          exact max_eq_left (by linarith)
        have hz : rowMass Z i ≤ 1 := by
          rw [hrowsum, hd]
          have hcorr_i := hrowcorr i
          rw [hd] at hcorr_i
          linarith
        have hy : rowSurplus Y i = 0 := by
          simp [rowSurplus, max_eq_right (by linarith : rowMass Y i - 1 ≤ 0)]
        have hz' : rowSurplus Z i = 0 := by
          simp [rowSurplus, max_eq_right (by linarith : rowMass Z i - 1 ≤ 0)]
        rw [hy, hz']
      · have hd : rowShortfall Y i = 0 := by
          unfold rowShortfall
          exact max_eq_right (by linarith)
        have hz : rowMass Z i = rowMass Y i := by
          rw [hrowsum, hd]
          ring
        rw [rowSurplus, rowSurplus, hz]
    · intro i g
      exact le_add_of_nonneg_right (hcorr i g)
    · intro i g hg
      simp [Z, fillMissingColumns, hg]
    · calc
        (∑ i : Fin n, ∑ g : Fin n, |Z i g - Y i g|) =
            ∑ g : Fin n, ∑ i : Fin n,
              rowShortfall Y i * columnShortfall Y g / D := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro g _
              apply Finset.sum_congr rfl
              intro i _
              have heq : Z i g - Y i g =
                  rowShortfall Y i * columnShortfall Y g / D := by
                unfold Z fillMissingColumns
                ring
              rw [heq, abs_of_nonneg (hcorr i g)]
        _ = ∑ g : Fin n, columnShortfall Y g := by
          apply Finset.sum_congr rfl
          intro g _
          calc
            (∑ i : Fin n,
                rowShortfall Y i * columnShortfall Y g / D) =
                D * columnShortfall Y g / D := by
                  rw [← Finset.sum_div, Finset.sum_mul]
            _ = columnShortfall Y g := by
              field_simp
  · have hD : D = 0 := hDzero.symm
    have hCzero : C = 0 := le_antisymm (by simpa [hD] using hCD) hC
    have hc0 (g : Fin n) : columnShortfall Y g = 0 := by
      exact ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hc j)).mp hCzero
        g) (Finset.mem_univ g)
    refine ⟨Y, ⟨hYnonneg, ?_⟩, hSupport, ?_, ?_, ?_, ?_⟩
    · intro g
      have hg := hc0 g
      unfold columnShortfall at hg
      linarith
    · intro i
      exact le_rfl
    · intro i g
      exact le_rfl
    · intro i g _
      rfl
    · simpa using hCzero.symm

end FairDivision.Finite
