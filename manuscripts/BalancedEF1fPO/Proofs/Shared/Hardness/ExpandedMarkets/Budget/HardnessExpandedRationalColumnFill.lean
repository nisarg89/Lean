import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalRecoveryFormulas
import FairDivision.Finite.ExactFairness.SupportedTransportationSelectedFill
import FairDivision.Finite.ExactFairness.SupportedTransportationColumnFill
import Mathlib.Tactic

/-!
# Rational column completion for the FE recovered source allocation

The paper's first completion stage is the matched-column fill followed
by the rank-one zero-price fill. Both use only finite sums, comparisons,
and rational arithmetic on rational input. These definitions isolate
those computations from the real inequalities in the existing proof.
The supported row correction is a separate finite algorithm.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalColumnFill

open FairDivision.Finite

/-- Missing column mass in the rational source projection. -/
def columnShortfallRat {n : ℕ}
    (Y : Fin n → Fin n → ℚ) (g : Fin n) : ℚ :=
  1 - ∑ i : Fin n, Y i g

/-- The available row mass below the unit target. -/
def rowShortfallRat {n : ℕ}
    (Y : Fin n → Fin n → ℚ) (i : Fin n) : ℚ :=
  max (1 - ∑ g : Fin n, Y i g) 0

/-- The rational selected-column formula adds the entire column
shortfall to its matched allowed row. -/
def fillSelectedColumnsRat {n : ℕ}
    (Y : Fin n → Fin n → ℚ) (S : Finset (Fin n))
    (f : Fin n → Fin n) (i g : Fin n) : ℚ :=
  Y i g + if g ∈ S ∧ i = f g then columnShortfallRat Y g else 0

/-- The rational rank-one fill for the remaining zero-price columns. -/
def fillMissingColumnsRat {n : ℕ}
    (Y : Fin n → Fin n → ℚ) (i g : Fin n) : ℚ :=
  Y i g + rowShortfallRat Y i * columnShortfallRat Y g /
    (∑ j : Fin n, rowShortfallRat Y j)

/-- Rational missing column mass casts to the real notion used in the
source proof. -/
theorem columnShortfallRat_cast {n : ℕ}
    (Y : Fin n → Fin n → ℚ) (g : Fin n) :
    (columnShortfallRat Y g : ℝ) =
      columnShortfall (fun i h => (Y i h : ℝ)) g := by
  simp [columnShortfallRat, columnShortfall, Rat.cast_sum]

/-- Rational row shortfall casts to the real notion. -/
theorem rowShortfallRat_cast {n : ℕ}
    (Y : Fin n → Fin n → ℚ) (i : Fin n) :
    (rowShortfallRat Y i : ℝ) =
      rowShortfall (fun a h => (Y a h : ℝ)) i := by
  have hmass :
      ((∑ g : Fin n, Y i g : ℚ) : ℝ) =
        ∑ g : Fin n, (Y i g : ℝ) := by simp
  by_cases h : (1 : ℚ) - ∑ g : Fin n, Y i g ≤ 0
  · have hr : (1 : ℝ) - ∑ g : Fin n, (Y i g : ℝ) ≤ 0 := by
      exact_mod_cast h
    simp [rowShortfallRat, rowShortfall, rowMass,
      max_eq_right h, max_eq_right hr]
  · have hpos : (0 : ℚ) ≤ 1 - ∑ g : Fin n, Y i g := by
      exact le_of_lt (lt_of_not_ge h)
    have hr : (0 : ℝ) ≤ 1 - ∑ g : Fin n, (Y i g : ℝ) := by
      exact_mod_cast hpos
    simp [rowShortfallRat, rowShortfall, rowMass,
      max_eq_left hpos, max_eq_left hr,
      Rat.cast_sum]

/-- The matched-column computation is exactly the real formula in the
existing finite transportation proof. -/
theorem fillSelectedColumnsRat_cast {n : ℕ}
    (Y : Fin n → Fin n → ℚ) (S : Finset (Fin n))
    (f : Fin n → Fin n) (i g : Fin n) :
    (fillSelectedColumnsRat Y S f i g : ℝ) =
      fillSelectedColumns (fun a h => (Y a h : ℝ)) S f i g := by
  classical
  by_cases h : g ∈ S ∧ i = f g
  · simp [fillSelectedColumnsRat, fillSelectedColumns,
      h, columnShortfallRat_cast]
  · simp [fillSelectedColumnsRat, fillSelectedColumns, h]

/-- The rank-one fill also agrees exactly with the real formula. -/
theorem fillMissingColumnsRat_cast {n : ℕ}
    (Y : Fin n → Fin n → ℚ) (i g : Fin n) :
    (fillMissingColumnsRat Y i g : ℝ) =
      fillMissingColumns (fun a h => (Y a h : ℝ)) i g := by
  simp [fillMissingColumnsRat, fillMissingColumns,
    rowShortfallRat_cast, columnShortfallRat_cast,
    Rat.cast_sum]

/-- The two explicit column stages, still before supported row
correction. The selected set is exactly the positive-price columns. -/
def fillSourceColumnsRat {n : ℕ}
    (Y : Fin n → Fin n → ℚ) (q : Fin n → ℚ)
    (f : Fin n → Fin n) : Fin n → Fin n → ℚ :=
  let S := Finset.univ.filter (fun g : Fin n => q g ≠ 0)
  fillMissingColumnsRat (fillSelectedColumnsRat Y S f)

end RationalColumnFill
end FairDivision.FE.Hardness
