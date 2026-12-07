import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLPHeight
import Lax109476Proofs.RationalArithmeticBounds
import Mathlib.Tactic

/-!
# Heights of the computed source-column bank entries

The retained matrix, prices, and cap are rational.  The row cap and
surplus budget are finite sums of their products and shortfalls.  The
same rational-arithmetic height lemmas used by the exact LP library
bound every derived bank coordinate without an external axiom.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SourceColumnLP

open FairDivision.Optimization

open RationalColumnFill
open Lax109476Proofs.RationalArithmeticBounds

/-- Height of one row or column sum of input matrix entries. -/
def matrixSumHeight (n H : ℕ) : ℕ := (2 * H) ^ n

/-- Height of a row surplus or column deficit. -/
def shortfallHeight (n H : ℕ) : ℕ :=
  2 * matrixSumHeight n H

/-- Number of selected positive-price columns. -/
def selectedCount {n : ℕ} (q : Fin n → ℚ) : ℕ :=
  (Finset.univ.filter (fun g : Fin n => q g ≠ 0)).card

/-- Height of the selected-column deficit. -/
def selectedHeight {n : ℕ}
    (q : Fin n → ℚ) (H : ℕ) : ℕ :=
  (2 * shortfallHeight n H) ^ selectedCount q

/-- Height of the total row-surplus sum. -/
def surplusSumHeight (n H : ℕ) : ℕ :=
  (2 * shortfallHeight n H) ^ n

/-- Height of the final surplus-budget bank cell. -/
def budgetHeight {n : ℕ}
    (q : Fin n → ℚ) (H : ℕ) : ℕ :=
  2 * surplusSumHeight n H * selectedHeight q H

/-- Height of a row's raw price-weighted allocation. -/
def priceSumHeight (n HY HQ : ℕ) : ℕ :=
  (2 * (HQ * HY)) ^ n

/-- Height of a row's completed expenditure cap. -/
def priceCapHeight {n : ℕ}
    (q : Fin n → ℚ) (HY HQ HM : ℕ) : ℕ :=
  2 * priceSumHeight n HY HQ *
    (HM * selectedHeight q HY)

theorem matrixSum_height {n HY : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (hY : ∀ i g, Height (Y i g) HY)
    (i : Fin n) :
    Height (∑ g : Fin n, Y i g)
      (matrixSumHeight n HY) := by
  simpa [matrixSumHeight] using
    height_sum Finset.univ (fun g : Fin n => Y i g)
      HY (by intro g _; exact hY i g)

theorem columnSum_height {n HY : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (hY : ∀ i g, Height (Y i g) HY)
    (g : Fin n) :
    Height (∑ i : Fin n, Y i g)
      (matrixSumHeight n HY) := by
  simpa [matrixSumHeight] using
    height_sum Finset.univ (fun i : Fin n => Y i g)
      HY (by intro i _; exact hY i g)

theorem columnShortfall_height {n HY : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (hY : ∀ i g, Height (Y i g) HY)
    (g : Fin n) :
    Height (columnShortfallRat Y g)
      (shortfallHeight n HY) := by
  have hsum := columnSum_height Y hY g
  have hone : Height (1 : ℚ) 1 :=
    height_nat 1 1 (by decide) (by decide)
  simpa [columnShortfallRat, shortfallHeight] using
    height_sub (1 : ℚ) (∑ i : Fin n, Y i g)
      1 (matrixSumHeight n HY) hone hsum

theorem rowSurplus_height {n HY : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (hY : ∀ i g, Height (Y i g) HY)
    (i : Fin n) :
    Height (rowSurplusRat Y i)
      (shortfallHeight n HY) := by
  have hsum := matrixSum_height Y hY i
  have hone : Height (1 : ℚ) 1 :=
    height_nat 1 1 (by decide) (by decide)
  have hdiff :
      Height ((∑ g : Fin n, Y i g) - 1)
        (shortfallHeight n HY) := by
    simpa [shortfallHeight] using
      height_sub (∑ g : Fin n, Y i g) (1 : ℚ)
        (matrixSumHeight n HY) 1 hsum hone
  by_cases h : (∑ g : Fin n, Y i g) - 1 ≤ 0
  · have hHY : 0 < HY := (Y i i).den_pos.trans_le (hY i i).2
    have hPower : 0 < (2 * HY) ^ n := pow_pos (by omega) _
    have hzero : Height (0 : ℚ)
        (shortfallHeight n HY) :=
      height_mono 0 height_zero (by
        dsimp [shortfallHeight, matrixSumHeight]
        omega)
    simpa [rowSurplusRat, max_eq_right h] using hzero
  · have hnonneg : (0 : ℚ) ≤
        (∑ g : Fin n, Y i g) - 1 :=
      le_of_lt (lt_of_not_ge h)
    simpa [rowSurplusRat, max_eq_left hnonneg] using
      hdiff

theorem selectedDeficit_height {n HY : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ)
    (hY : ∀ i g, Height (Y i g) HY) :
    Height (selectedDeficit Y q)
      (selectedHeight q HY) := by
  unfold selectedDeficit
  simpa [selectedHeight, selectedCount] using
    height_sum
      (Finset.univ.filter (fun g : Fin n => q g ≠ 0))
      (fun g => columnShortfallRat Y g)
      (shortfallHeight n HY)
      (by intro g _; exact columnShortfall_height Y hY g)

theorem surplusSum_height {n HY : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (hY : ∀ i g, Height (Y i g) HY) :
    Height (∑ i : Fin n, rowSurplusRat Y i)
      (surplusSumHeight n HY) := by
  simpa [surplusSumHeight] using
    height_sum Finset.univ
      (fun i : Fin n => rowSurplusRat Y i)
      (shortfallHeight n HY)
      (by intro i _; exact rowSurplus_height Y hY i)

theorem surplusBudget_height {n HY : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ)
    (hY : ∀ i g, Height (Y i g) HY) :
    Height (surplusBudget Y q)
      (budgetHeight q HY) := by
  simpa [surplusBudget, budgetHeight] using
    height_add
      (∑ i : Fin n, rowSurplusRat Y i)
      (selectedDeficit Y q)
      (surplusSumHeight n HY)
      (selectedHeight q HY)
      (surplusSum_height Y hY)
      (selectedDeficit_height Y q hY)

theorem priceSum_height {n HY HQ : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ)
    (hY : ∀ i g, Height (Y i g) HY)
    (hq : ∀ g, Height (q g) HQ)
    (i : Fin n) :
    Height (∑ g : Fin n, q g * Y i g)
      (priceSumHeight n HY HQ) := by
  simpa [priceSumHeight] using
    height_sum Finset.univ
      (fun g : Fin n => q g * Y i g)
      (HQ * HY)
      (by
        intro g _
        exact height_mul (q g) (Y i g)
          HQ HY (hq g) (hY i g))

theorem rowPriceCap_height {n HY HQ HM : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) (M : ℚ)
    (hY : ∀ i g, Height (Y i g) HY)
    (hq : ∀ g, Height (q g) HQ)
    (hM : Height M HM)
    (i : Fin n) :
    Height (rowPriceCap Y q M i)
      (priceCapHeight q HY HQ HM) := by
  have hprice := priceSum_height Y q hY hq i
  have hD := selectedDeficit_height Y q hY
  have hMD := height_mul M (selectedDeficit Y q)
    HM (selectedHeight q HY) hM hD
  simpa [rowPriceCap, priceCapHeight] using
    height_add
      (∑ g : Fin n, q g * Y i g)
      (M * selectedDeficit Y q)
      (priceSumHeight n HY HQ)
      (HM * selectedHeight q HY)
      hprice hMD

/-- All derived bank data meet explicit heights computed from the
three input-coordinate heights. -/
theorem program_height_from_inputs
    {n HY HQ HM : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) (M : ℚ)
    (hY : ∀ i g, Height (Y i g) HY)
    (hq : ∀ g, Height (q g) HQ)
    (hM : Height M HM) :
    ∀ z ∈ flatProgramData (program allowed Y q M),
      Height z
        (queryHeight HY HQ
          (priceCapHeight q HY HQ HM)
          (budgetHeight q HY)) := by
  exact program_height allowed Y q M hY hq
    (rowPriceCap_height Y q M hY hq hM)
    (surplusBudget_height Y q hY)

end SourceColumnLP
end FairDivision.FE.Hardness
