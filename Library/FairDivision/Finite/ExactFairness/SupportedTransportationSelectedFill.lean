import FairDivision.Finite.ExactFairness.SupportedTransportationImbalance

/-!
# Filling selected columns into their matched rows

The positive-price source columns are completed before the rank-one
zero-price fill. Their missing mass is sent to an allowed matching
owner, preserving support and increasing total row surplus by no more
than the mass added.
-/

set_option autoImplicit false

namespace FairDivision.Finite

/-- Fill each selected deficient column into its prescribed owner. -/
noncomputable def fillSelectedColumns {n : ℕ}
    (Y : Fin n → Fin n → ℝ) (S : Finset (Fin n))
    (f : Fin n → Fin n) (i g : Fin n) : ℝ :=
  Y i g + if g ∈ S ∧ i = f g then columnShortfall Y g else 0

/-- Selected-column completion preserves support, fills exactly the
selected columns, and charges their missing mass to total row surplus. -/
theorem exists_selectedColumnFill {n : ℕ}
    (E : Fin n → Fin n → Prop)
    (Y : Fin n → Fin n → ℝ) (S : Finset (Fin n))
    (f : Fin n → Fin n)
    (hYnonneg : ∀ i g, 0 ≤ Y i g)
    (hcol : ∀ g, (∑ i : Fin n, Y i g) ≤ 1)
    (hSupport : SupportedOn E Y)
    (howner : ∀ g ∈ S, E (f g) g) :
    ∃ Z : Fin n → Fin n → ℝ,
      (∀ i g, 0 ≤ Z i g) ∧ SupportedOn E Z ∧
      (∀ g, (∑ i : Fin n, Z i g) ≤ 1) ∧
      (∀ g ∈ S, (∑ i : Fin n, Z i g) = 1) ∧
      (∀ i g, g ∉ S → Z i g = Y i g) ∧
      (∀ i g, Y i g ≤ Z i g) ∧
      (∑ i : Fin n, rowSurplus Z i) ≤
        (∑ i : Fin n, rowSurplus Y i) +
          ∑ g ∈ S, columnShortfall Y g ∧
      (∑ i : Fin n, ∑ g : Fin n, |Z i g - Y i g|) =
        ∑ g ∈ S, columnShortfall Y g := by
  classical
  let Z := fillSelectedColumns Y S f
  have hc (g : Fin n) : 0 ≤ columnShortfall Y g := by
    unfold columnShortfall
    linarith [hcol g]
  have hdelta (i g : Fin n) : 0 ≤ Z i g - Y i g := by
    dsimp [Z, fillSelectedColumns]
    split_ifs <;> linarith [hc g]
  have hcolsum (g : Fin n) :
      (∑ i : Fin n, Z i g) =
        (∑ i : Fin n, Y i g) +
          (if g ∈ S then columnShortfall Y g else 0) := by
    by_cases hg : g ∈ S <;>
      simp [Z, fillSelectedColumns, Finset.sum_add_distrib, hg]
  have hrowadd (i : Fin n) :
      rowMass Z i - rowMass Y i =
        ∑ g : Fin n, (Z i g - Y i g) := by
    simp [rowMass, Finset.sum_sub_distrib]
  have htotaladd :
      (∑ i : Fin n, (rowMass Z i - rowMass Y i)) =
        ∑ g ∈ S, columnShortfall Y g := by
    calc
      (∑ i : Fin n, (rowMass Z i - rowMass Y i)) =
          (∑ i : Fin n, ∑ g : Fin n, Z i g) -
            (∑ i : Fin n, ∑ g : Fin n, Y i g) := by
              simp only [rowMass, Finset.sum_sub_distrib]
      _ = (∑ g : Fin n, ∑ i : Fin n, Z i g) -
            (∑ g : Fin n, ∑ i : Fin n, Y i g) := by
              congr 1 <;> rw [Finset.sum_comm]
      _ = ∑ g : Fin n,
            ((∑ i : Fin n, Z i g) -
              (∑ i : Fin n, Y i g)) := by
              rw [Finset.sum_sub_distrib]
      _ = ∑ g ∈ S, columnShortfall Y g := by
            simp [hcolsum]
  have hsurplusPoint (i : Fin n) :
      rowSurplus Z i ≤ rowSurplus Y i +
        (rowMass Z i - rowMass Y i) := by
    have hrowdiff : 0 ≤ rowMass Z i - rowMass Y i := by
      rw [hrowadd]
      exact Finset.sum_nonneg (fun g _ => hdelta i g)
    unfold rowSurplus
    apply max_le
    · linarith [le_max_left (rowMass Y i - 1) (0 : ℝ)]
    · linarith [le_max_right (rowMass Y i - 1) (0 : ℝ)]
  refine ⟨Z, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i g
    linarith [hYnonneg i g, hdelta i g]
  · intro i g hig
    by_cases hsel : g ∈ S ∧ i = f g
    · simpa [hsel.2] using howner g hsel.1
    · have hsame : Z i g = Y i g := by
        simp [Z, fillSelectedColumns, hsel]
      exact hSupport i g (by simpa [hsame] using hig)
  · intro g
    by_cases hg : g ∈ S
    · rw [hcolsum, if_pos hg]
      unfold columnShortfall
      linarith
    · simpa [hcolsum, hg] using hcol g
  · intro g hg
    rw [hcolsum, if_pos hg]
    unfold columnShortfall
    ring
  · intro i g hg
    simp [Z, fillSelectedColumns, hg]
  · intro i g
    linarith [hdelta i g]
  · calc
      (∑ i : Fin n, rowSurplus Z i) ≤
          ∑ i : Fin n, (rowSurplus Y i +
            (rowMass Z i - rowMass Y i)) := by
              apply Finset.sum_le_sum
              intro i _
              exact hsurplusPoint i
      _ = (∑ i : Fin n, rowSurplus Y i) +
            ∑ g ∈ S, columnShortfall Y g := by
              rw [Finset.sum_add_distrib, htotaladd]
  · calc
      (∑ i : Fin n, ∑ g : Fin n, |Z i g - Y i g|) =
          ∑ i : Fin n, (rowMass Z i - rowMass Y i) := by
            apply Finset.sum_congr rfl
            intro i _
            calc
              (∑ g : Fin n, |Z i g - Y i g|) =
                  ∑ g : Fin n, (Z i g - Y i g) := by
                    apply Finset.sum_congr rfl
                    intro g _
                    exact abs_of_nonneg (hdelta i g)
              _ = rowMass Z i - rowMass Y i := (hrowadd i).symm
      _ = ∑ g ∈ S, columnShortfall Y g := htotaladd

end FairDivision.Finite
