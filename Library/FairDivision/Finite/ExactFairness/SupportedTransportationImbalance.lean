import FairDivision.Finite.ExactFairness.SupportedTransportationBasic

/-!
# Row surplus and shortfall identities

These finite identities drive the source-column completion and quantify
the mass subsequently repaired by supported transportation.
-/

set_option autoImplicit false

namespace FairDivision.Finite

/-- Positive mass in a row above its unit target. -/
def rowSurplus {n : ℕ} (Y : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  max (rowMass Y i - 1) 0

/-- Mass still available below the unit target in a row. -/
def rowShortfall {n : ℕ} (Y : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  max (1 - rowMass Y i) 0

/-- Mass missing from a unit-supply column. -/
def columnShortfall {n : ℕ} (Y : Fin n → Fin n → ℝ) (g : Fin n) : ℝ :=
  1 - ∑ i : Fin n, Y i g

theorem rowSurplus_nonneg {n : ℕ}
    (Y : Fin n → Fin n → ℝ) (i : Fin n) :
    0 ≤ rowSurplus Y i := le_max_right _ _

theorem rowShortfall_nonneg {n : ℕ}
    (Y : Fin n → Fin n → ℝ) (i : Fin n) :
    0 ≤ rowShortfall Y i := le_max_right _ _

/-- At one row, shortfall minus surplus equals the signed deficit. -/
theorem rowShortfall_sub_surplus {n : ℕ}
    (Y : Fin n → Fin n → ℝ) (i : Fin n) :
    rowShortfall Y i - rowSurplus Y i = 1 - rowMass Y i := by
  unfold rowShortfall rowSurplus
  by_cases h : rowMass Y i ≤ 1
  · have hshort : 0 ≤ 1 - rowMass Y i := by linarith
    have hsurplus : rowMass Y i - 1 ≤ 0 := by linarith
    rw [max_eq_left hshort, max_eq_right hsurplus]
    ring
  · have hshort : 1 - rowMass Y i ≤ 0 := by linarith
    have hsurplus : 0 ≤ rowMass Y i - 1 := by linarith
    rw [max_eq_right hshort, max_eq_left hsurplus]
    ring

/-- Total row shortfall minus total surplus is exactly the total
missing column mass, without a sign assumption on individual columns. -/
theorem sum_rowShortfall_sub_surplus_eq_sum_columnShortfall {n : ℕ}
    (Y : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, rowShortfall Y i) -
      (∑ i : Fin n, rowSurplus Y i) =
      ∑ g : Fin n, columnShortfall Y g := by
  calc
    (∑ i : Fin n, rowShortfall Y i) -
        (∑ i : Fin n, rowSurplus Y i) =
        ∑ i : Fin n, (rowShortfall Y i - rowSurplus Y i) := by
          rw [Finset.sum_sub_distrib]
    _ = ∑ i : Fin n, (1 - rowMass Y i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact rowShortfall_sub_surplus Y i
    _ = (n : ℝ) - ∑ i : Fin n, ∑ g : Fin n, Y i g := by
      simp [rowMass, Finset.sum_sub_distrib]
    _ = (n : ℝ) - ∑ g : Fin n, ∑ i : Fin n, Y i g := by
      rw [Finset.sum_comm]
    _ = ∑ g : Fin n, columnShortfall Y g := by
      simp [columnShortfall, Finset.sum_sub_distrib]


/-- The total missing column mass never exceeds total row shortfall;
row surplus accounts for the difference. -/
theorem sum_columnShortfall_le_sum_rowShortfall {n : ℕ}
    (Y : Fin n → Fin n → ℝ) :
    (∑ g : Fin n, columnShortfall Y g) ≤
      ∑ i : Fin n, rowShortfall Y i := by
  have hsurplus : 0 ≤ ∑ i : Fin n, rowSurplus Y i :=
    Finset.sum_nonneg (fun i _ => rowSurplus_nonneg Y i)
  linarith [sum_rowShortfall_sub_surplus_eq_sum_columnShortfall Y]

/-- Under exact unit column supply, surplus and shortfall are equal. -/
theorem sum_rowSurplus_eq_sum_rowShortfall_of_columnStochastic {n : ℕ}
    (Y : Fin n → Fin n → ℝ) (hY : IsColumnStochastic Y) :
    (∑ i : Fin n, rowSurplus Y i) =
      ∑ i : Fin n, rowShortfall Y i := by
  have hgap : (∑ g : Fin n, columnShortfall Y g) = 0 := by
    simp [columnShortfall, hY.2]
  linarith [sum_rowShortfall_sub_surplus_eq_sum_columnShortfall Y]

end FairDivision.Finite
