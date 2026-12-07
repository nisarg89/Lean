import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalMissingFillProperties
import Mathlib.Tactic

/-!
# Rational rank-one column fill with row-surplus control

This completes the arithmetic portion of the manuscript's zero-price
column fill over rational matrices. The rational output has unit
columns and no greater row surplus; the supported row correction is
then applied to it.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalColumnFill

open FairDivision.Finite

/-- Rational row mass above its unit target. -/
def rowSurplusRat {n : ℕ}
    (Y : Fin n → Fin n → ℚ) (i : Fin n) : ℚ :=
  max ((∑ g : Fin n, Y i g) - 1) 0

/-- Rational row surplus casts to the real transport quantity. -/
theorem rowSurplusRat_cast {n : ℕ}
    (Y : Fin n → Fin n → ℚ) (i : Fin n) :
    (rowSurplusRat Y i : ℝ) =
      rowSurplus (fun a g => (Y a g : ℝ)) i := by
  by_cases h : (∑ g : Fin n, Y i g) - 1 ≤ 0
  · have hr : (∑ g : Fin n, (Y i g : ℝ)) - 1 ≤ 0 := by
      exact_mod_cast h
    simp [rowSurplusRat, rowSurplus, rowMass,
      max_eq_right h, max_eq_right hr]
  · have hpos : (0 : ℚ) ≤
        (∑ g : Fin n, Y i g) - 1 :=
      le_of_lt (lt_of_not_ge h)
    have hr : (0 : ℝ) ≤
        (∑ g : Fin n, (Y i g : ℝ)) - 1 := by
      exact_mod_cast hpos
    simp [rowSurplusRat, rowSurplus, rowMass,
      max_eq_left hpos, max_eq_left hr]

/-- Total rational column deficit is bounded by total row shortfall. -/
theorem sum_columnShortfallRat_le_rowShortfallRat {n : ℕ}
    (Y : Fin n → Fin n → ℚ) :
    (∑ g : Fin n, columnShortfallRat Y g) ≤
      ∑ i : Fin n, rowShortfallRat Y i := by
  have hreal :=
    sum_columnShortfall_le_sum_rowShortfall
      (fun i g => (Y i g : ℝ))
  simp only [← columnShortfallRat_cast,
    ← rowShortfallRat_cast, ← Rat.cast_sum] at hreal
  exact_mod_cast hreal

/-- Exact row mass after the rational rank-one fill. -/
theorem fillMissingColumnsRat_rowMass {n : ℕ}
    (Y : Fin n → Fin n → ℚ) (i : Fin n) :
    (∑ g : Fin n, fillMissingColumnsRat Y i g) =
      (∑ g : Fin n, Y i g) +
        rowShortfallRat Y i *
          (∑ g : Fin n, columnShortfallRat Y g) /
          (∑ j : Fin n, rowShortfallRat Y j) := by
  simp [fillMissingColumnsRat,
    Finset.sum_add_distrib,
    ← Finset.sum_div, Finset.mul_sum]

/-- The rational column fill cannot raise any row's surplus. -/
theorem fillMissingColumnsRat_rowSurplus_le {n : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (hcol : ∀ g, (∑ i : Fin n, Y i g) ≤ 1)
    (i : Fin n) :
    rowSurplusRat (fillMissingColumnsRat Y) i ≤
      rowSurplusRat Y i := by
  let D : ℚ := ∑ j : Fin n, rowShortfallRat Y j
  let C : ℚ := ∑ g : Fin n, columnShortfallRat Y g
  have hCD : C ≤ D :=
    sum_columnShortfallRat_le_rowShortfallRat Y
  have hD0 : 0 ≤ D :=
    Finset.sum_nonneg (fun j _ => rowShortfallRat_nonneg Y j)
  have hC0 : 0 ≤ C :=
    Finset.sum_nonneg
      (fun g _ => columnShortfallRat_nonneg Y hcol g)
  have hrow := fillMissingColumnsRat_rowMass Y i
  change (∑ g : Fin n, fillMissingColumnsRat Y i g) =
    (∑ g : Fin n, Y i g) +
      rowShortfallRat Y i * C / D at hrow
  rcases lt_or_eq_of_le hD0 with hDpos | hDzero
  · have hcorr : rowShortfallRat Y i * C / D ≤
        rowShortfallRat Y i := by
      apply (div_le_iff₀ hDpos).mpr
      exact mul_le_mul_of_nonneg_left hCD
        (rowShortfallRat_nonneg Y i)
    by_cases hi : (∑ g : Fin n, Y i g) ≤ 1
    · have hshort : rowShortfallRat Y i =
          1 - ∑ g : Fin n, Y i g := by
        unfold rowShortfallRat
        exact max_eq_left (by linarith)
      have hz : (∑ g : Fin n,
          fillMissingColumnsRat Y i g) ≤ 1 := by
        rw [hrow, hshort]
        rw [hshort] at hcorr
        linarith
      have hy : rowSurplusRat Y i = 0 := by
        simp [rowSurplusRat,
          max_eq_right (by linarith :
            (∑ g : Fin n, Y i g) - 1 ≤ 0)]
      have hz' : rowSurplusRat
          (fillMissingColumnsRat Y) i = 0 := by
        simp [rowSurplusRat,
          max_eq_right (by linarith :
            (∑ g : Fin n,
              fillMissingColumnsRat Y i g) - 1 ≤ 0)]
      rw [hy, hz']
    · have hshort : rowShortfallRat Y i = 0 := by
        unfold rowShortfallRat
        exact max_eq_right (by linarith)
      have hz : (∑ g : Fin n,
          fillMissingColumnsRat Y i g) =
            ∑ g : Fin n, Y i g := by
        rw [hrow, hshort]
        ring
      simp [rowSurplusRat, hz]
  · have hD : D = 0 := hDzero.symm
    have hshort : rowShortfallRat Y i = 0 := by
      have hsum :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => rowShortfallRat_nonneg Y j)).mp hD
      exact hsum i (Finset.mem_univ i)
    have hz : (∑ g : Fin n,
        fillMissingColumnsRat Y i g) =
          ∑ g : Fin n, Y i g := by
      rw [hrow, hshort]
      ring
    simp [rowSurplusRat, hz]

end RationalColumnFill
end FairDivision.FE.Hardness
