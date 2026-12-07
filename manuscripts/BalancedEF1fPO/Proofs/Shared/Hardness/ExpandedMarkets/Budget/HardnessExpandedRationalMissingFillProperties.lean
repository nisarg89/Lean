import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalSimplePath
import Mathlib.Tactic

/-!
# Exact rational rank-one column completion

After the selected positive-price columns are filled, the remaining
short columns have zero price and allow every buyer. The manuscript's
rank-one formula is rational on rational input. These statements keep
its column and support properties available to the finite answer map.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalColumnFill

/-- Every column shortfall is nonnegative under subunit supply. -/
theorem columnShortfallRat_nonneg {n : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (hcol : ∀ g, (∑ i : Fin n, Y i g) ≤ 1)
    (g : Fin n) :
    0 ≤ columnShortfallRat Y g := by
  unfold columnShortfallRat
  linarith [hcol g]

/-- Every row shortfall is nonnegative by its maximum definition. -/
theorem rowShortfallRat_nonneg {n : ℕ}
    (Y : Fin n → Fin n → ℚ) (i : Fin n) :
    0 ≤ rowShortfallRat Y i := by
  exact le_max_right _ _

/-- The rank-one formula exactly fills a column when the total
available row shortfall is positive. -/
theorem fillMissingColumnsRat_columnSum {n : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (g : Fin n)
    (hD : 0 < ∑ i : Fin n, rowShortfallRat Y i) :
    (∑ i : Fin n, fillMissingColumnsRat Y i g) = 1 := by
  let D : ℚ := ∑ i : Fin n, rowShortfallRat Y i
  have hDne : D ≠ 0 := ne_of_gt hD
  calc
    (∑ i : Fin n, fillMissingColumnsRat Y i g) =
        (∑ i : Fin n, Y i g) +
          (∑ i : Fin n,
            rowShortfallRat Y i * columnShortfallRat Y g / D) := by
              simp [fillMissingColumnsRat, D,
                Finset.sum_add_distrib]
    _ = (∑ i : Fin n, Y i g) +
          D * columnShortfallRat Y g / D := by
            rw [← Finset.sum_div, Finset.sum_mul]
    _ = 1 := by
      rw [mul_div_cancel_left₀ _ hDne]
      unfold columnShortfallRat
      ring

/-- Every entry increases by a nonnegative rational amount. -/
theorem fillMissingColumnsRat_mono {n : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (hcol : ∀ g, (∑ i : Fin n, Y i g) ≤ 1)
    (i g : Fin n) :
    Y i g ≤ fillMissingColumnsRat Y i g := by
  have hnum : 0 ≤
      rowShortfallRat Y i * columnShortfallRat Y g :=
    mul_nonneg (rowShortfallRat_nonneg Y i)
      (columnShortfallRat_nonneg Y hcol g)
  have hden : 0 ≤ ∑ j : Fin n, rowShortfallRat Y j :=
    Finset.sum_nonneg (fun j _ => rowShortfallRat_nonneg Y j)
  unfold fillMissingColumnsRat
  exact le_add_of_nonneg_right (div_nonneg hnum hden)

/-- The rank-one fill keeps all entries nonnegative. -/
theorem fillMissingColumnsRat_nonneg {n : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (hY : ∀ i g, 0 ≤ Y i g)
    (hcol : ∀ g, (∑ i : Fin n, Y i g) ≤ 1)
    (i g : Fin n) :
    0 ≤ fillMissingColumnsRat Y i g :=
  (hY i g).trans (fillMissingColumnsRat_mono Y hcol i g)

/-- A column with no shortfall is unchanged. -/
theorem fillMissingColumnsRat_fullColumn {n : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (i g : Fin n)
    (hfull : columnShortfallRat Y g = 0) :
    fillMissingColumnsRat Y i g = Y i g := by
  simp [fillMissingColumnsRat, hfull]

/-- The remaining deficient columns may create entries only where
all buyers are allowed. -/
theorem fillMissingColumnsRat_supported {n : ℕ}
    (E : Fin n → Fin n → Prop)
    (Y : Fin n → Fin n → ℚ)
    (hSupport : ∀ i g, Y i g ≠ 0 → E i g)
    (hMissingAllowed : ∀ i g,
      0 < columnShortfallRat Y g → E i g)
    (hcol : ∀ g, (∑ i : Fin n, Y i g) ≤ 1)
    (i g : Fin n)
    (hnew : fillMissingColumnsRat Y i g ≠ 0) :
    E i g := by
  by_cases hc : columnShortfallRat Y g = 0
  · have heq := fillMissingColumnsRat_fullColumn Y i g hc
    exact hSupport i g (by simpa [heq] using hnew)
  · have hpos : 0 < columnShortfallRat Y g :=
      lt_of_le_of_ne
        (columnShortfallRat_nonneg Y hcol g) (Ne.symm hc)
    exact hMissingAllowed i g hpos

/-- Filling a zero-price column changes no row's expenditure. -/
theorem fillMissingColumnsRat_price_preserved {n : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ)
    (hpaidFull : ∀ g, q g ≠ 0 →
      (∑ i : Fin n, Y i g) = 1)
    (i : Fin n) :
    (∑ g : Fin n, q g * fillMissingColumnsRat Y i g) =
      ∑ g : Fin n, q g * Y i g := by
  apply Finset.sum_congr rfl
  intro g _
  by_cases hq : q g = 0
  · simp [hq]
  · have hshort : columnShortfallRat Y g = 0 := by
      unfold columnShortfallRat
      rw [hpaidFull g hq]
      ring
    rw [fillMissingColumnsRat_fullColumn Y i g hshort]

end RationalColumnFill
end FairDivision.FE.Hardness
