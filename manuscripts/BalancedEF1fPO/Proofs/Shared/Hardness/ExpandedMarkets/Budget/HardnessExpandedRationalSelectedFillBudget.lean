import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalColumnCompletion
import Mathlib.Tactic

/-!
# Surplus budget for rational matched-column completion

The selected-column formula adds exactly the selected deficits. Since
it only raises entries, total row surplus rises by at most that amount.
The statement is phrased over rational data and then cast to the real
budget used by the FE recovery theorem.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalColumnFill

open FairDivision.Finite

/-- The selected rational fill adds exactly the deficits of the named
columns to total matrix mass. -/
theorem fillSelectedColumnsRat_total_add {n : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (S : Finset (Fin n)) (f : Fin n → Fin n) :
    (∑ i : Fin n, ∑ g : Fin n,
      (fillSelectedColumnsRat Y S f i g - Y i g)) =
      ∑ g ∈ S, columnShortfallRat Y g := by
  classical
  let Z := fillSelectedColumnsRat Y S f
  calc
    (∑ i : Fin n, ∑ g : Fin n, (Z i g - Y i g)) =
        ∑ g : Fin n, ∑ i : Fin n, (Z i g - Y i g) := by
          rw [Finset.sum_comm]
    _ = ∑ g : Fin n,
          ((∑ i : Fin n, Z i g) -
            (∑ i : Fin n, Y i g)) := by
          apply Finset.sum_congr rfl
          intro g _
          rw [Finset.sum_sub_distrib]
    _ = ∑ g ∈ S, columnShortfallRat Y g := by
          simp [fillSelectedColumnsRat_column_sum, Z]

/-- Total rational row surplus after matched-column fill is bounded
by its initial value plus the deficits that were filled. -/
theorem fillSelectedColumnsRat_surplus_le {n : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (S : Finset (Fin n)) (f : Fin n → Fin n)
    (hcol : ∀ g, (∑ i : Fin n, Y i g) ≤ 1) :
    (∑ i : Fin n,
      rowSurplusRat (fillSelectedColumnsRat Y S f) i) ≤
      (∑ i : Fin n, rowSurplusRat Y i) +
        (∑ g ∈ S, columnShortfallRat Y g) := by
  let Z := fillSelectedColumnsRat Y S f
  have hdelta : ∀ i g, 0 ≤ Z i g - Y i g := by
    intro i g
    exact sub_nonneg.mpr
      (fillSelectedColumnsRat_mono Y S f hcol i g)
  have hrowdelta : ∀ i,
      (∑ g : Fin n, Z i g) - (∑ g : Fin n, Y i g) =
        ∑ g : Fin n, (Z i g - Y i g) := by
    intro i
    simp [Finset.sum_sub_distrib]
  have hpoint : ∀ i,
      rowSurplusRat Z i ≤ rowSurplusRat Y i +
        ((∑ g : Fin n, Z i g) - (∑ g : Fin n, Y i g)) := by
    intro i
    have hd : 0 ≤ (∑ g : Fin n, Z i g) - (∑ g : Fin n, Y i g) := by
      rw [hrowdelta]
      exact Finset.sum_nonneg (fun g _ => hdelta i g)
    unfold rowSurplusRat
    apply max_le
    · linarith [le_max_left
        ((∑ g : Fin n, Y i g) - 1) (0 : ℚ)]
    · linarith [le_max_right
        ((∑ g : Fin n, Y i g) - 1) (0 : ℚ)]
  calc
    (∑ i : Fin n, rowSurplusRat Z i) ≤
        ∑ i : Fin n,
          (rowSurplusRat Y i +
            ((∑ g : Fin n, Z i g) - (∑ g : Fin n, Y i g))) := by
              apply Finset.sum_le_sum
              intro i _
              exact hpoint i
    _ = (∑ i : Fin n, rowSurplusRat Y i) +
          (∑ g ∈ S, columnShortfallRat Y g) := by
            rw [Finset.sum_add_distrib]
            have hmass :
                (∑ i : Fin n,
                  ((∑ g : Fin n, Z i g) - (∑ g : Fin n, Y i g))) =
                  ∑ i : Fin n, ∑ g : Fin n,
                    (Z i g - Y i g) := by
              apply Finset.sum_congr rfl
              intro i _
              exact hrowdelta i
            rw [hmass]
            exact congrArg (fun x =>
              (∑ i : Fin n, rowSurplusRat Y i) + x)
              (fillSelectedColumnsRat_total_add Y S f)

/-- The same selected-column budget in the real notation of the
quantitative source-recovery argument. -/
theorem fillSelectedColumnsRat_real_surplus_le {n : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (S : Finset (Fin n)) (f : Fin n → Fin n)
    (hcol : ∀ g, (∑ i : Fin n, Y i g) ≤ 1) :
    (∑ i : Fin n,
      rowSurplus
        (fun a g => (fillSelectedColumnsRat Y S f a g : ℝ)) i) ≤
      (∑ i : Fin n,
        rowSurplus (fun a g => (Y a g : ℝ)) i) +
        (∑ g ∈ S,
          columnShortfall (fun a h => (Y a h : ℝ)) g) := by
  have h := fillSelectedColumnsRat_surplus_le Y S f hcol
  have hr :
      ((∑ i : Fin n,
        rowSurplusRat (fillSelectedColumnsRat Y S f) i : ℚ) : ℝ) ≤
        ((∑ i : Fin n, rowSurplusRat Y i) : ℝ) +
          ((∑ g ∈ S, columnShortfallRat Y g) : ℝ) := by
    exact_mod_cast h
  simpa only [Rat.cast_sum, Rat.cast_add, rowSurplusRat_cast,
    columnShortfallRat_cast] using hr

end RationalColumnFill
end FairDivision.FE.Hardness
