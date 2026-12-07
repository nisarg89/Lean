import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalSelectedFillBudget
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessSourceDistanceBounds
import Mathlib.Tactic

/-!
# Price of the rational matched-column fill

Only selected positive-price columns change. Their total added mass is
the sum of their deficits, and the shared weighted-L1 inequality bounds
any buyer's extra expenditure by the maximum price times that sum.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalColumnFill

open FairDivision.Finite

/-- Entrywise L1 change of matched-column completion is exactly the
sum of selected deficits. -/
theorem fillSelectedColumnsRat_l1 {n : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (S : Finset (Fin n)) (f : Fin n → Fin n)
    (hcol : ∀ g, (∑ i : Fin n, Y i g) ≤ 1) :
    (∑ i : Fin n, ∑ g : Fin n,
      |fillSelectedColumnsRat Y S f i g - Y i g|) =
      ∑ g ∈ S, columnShortfallRat Y g := by
  calc
    _ = ∑ i : Fin n, ∑ g : Fin n,
          (fillSelectedColumnsRat Y S f i g - Y i g) := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro g _
            exact abs_of_nonneg (sub_nonneg.mpr
              (fillSelectedColumnsRat_mono Y S f hcol i g))
    _ = _ := fillSelectedColumnsRat_total_add Y S f

/-- Real-valued L1 change of the same rational operation. -/
theorem fillSelectedColumnsRat_real_l1 {n : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (S : Finset (Fin n)) (f : Fin n → Fin n)
    (hcol : ∀ g, (∑ i : Fin n, Y i g) ≤ 1) :
    (∑ i : Fin n, ∑ g : Fin n,
      |(fillSelectedColumnsRat Y S f i g : ℝ) -
        (Y i g : ℝ)|) =
      ∑ g ∈ S,
        columnShortfall (fun a h => (Y a h : ℝ)) g := by
  have h := fillSelectedColumnsRat_l1 Y S f hcol
  have hr := congrArg (fun t : ℚ => (t : ℝ)) h
  simpa only [Rat.cast_sum, Rat.cast_abs, Rat.cast_sub,
    columnShortfallRat_cast] using hr

/-- Any row's price increase is bounded by the maximum source price
times the selected-column shortfall. -/
theorem fillSelectedColumnsRat_price_le {n : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) (S : Finset (Fin n))
    (f : Fin n → Fin n) (M : ℚ)
    (hcol : ∀ g, (∑ i : Fin n, Y i g) ≤ 1)
    (hq0 : ∀ g, 0 ≤ q g)
    (hqM : ∀ g, q g ≤ M)
    (hM : 0 ≤ M)
    (i : Fin n) :
    (∑ g : Fin n, (q g : ℝ) *
      (fillSelectedColumnsRat Y S f i g : ℝ)) ≤
      (∑ g : Fin n, (q g : ℝ) * (Y i g : ℝ)) +
        (M : ℝ) *
          (∑ g ∈ S,
            columnShortfall
              (fun a h => (Y a h : ℝ)) g) := by
  have hq0r : ∀ g, 0 ≤ (q g : ℝ) := by
    intro g
    exact_mod_cast hq0 g
  have hqMr : ∀ g, (q g : ℝ) ≤ (M : ℝ) := by
    intro g
    exact_mod_cast hqM g
  have hMr : (0 : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast hM
  exact weightedRow_le_add_totalL1
    (fun g => (q g : ℝ))
    (fun a g => (Y a g : ℝ))
    (fun a g => (fillSelectedColumnsRat Y S f a g : ℝ))
    (M : ℝ)
    (∑ g ∈ S,
      columnShortfall (fun a h => (Y a h : ℝ)) g)
    hq0r hqMr hMr
    (le_of_eq (fillSelectedColumnsRat_real_l1 Y S f hcol)) i

end RationalColumnFill
end FairDivision.FE.Hardness
