import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedRationalSourceColumns
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalSelectedFillPrice
import Mathlib.Tactic

/-!
# Source-column completion expenditure bound over rational data

The second column fill touches only zero-price goods. The first fill
has the exact selected deficit L1 charge, so the usual price cap gives
the manuscript's rowwise expenditure estimate for the rational output.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalColumnFill

open FairDivision.Finite

/-- Rational two-stage column completion has the stated rowwise price
bound in its real interpretation. -/
theorem fillSourceColumnsRat_price_le {n : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) (f : Fin n → Fin n)
    (M : ℚ)
    (hcol : ∀ g, (∑ i : Fin n, Y i g) ≤ 1)
    (hq0 : ∀ g, 0 ≤ q g)
    (hqM : ∀ g, q g ≤ M)
    (hM : 0 ≤ M)
    (i : Fin n) :
    (∑ g : Fin n, (q g : ℝ) *
      (fillSourceColumnsRat Y q f i g : ℝ)) ≤
      (∑ g : Fin n, (q g : ℝ) * (Y i g : ℝ)) +
        (M : ℝ) *
          (∑ g ∈ Finset.univ.filter
              (fun g : Fin n => q g ≠ 0),
            columnShortfall
              (fun a h => (Y a h : ℝ)) g) := by
  let S : Finset (Fin n) :=
    Finset.univ.filter (fun g => q g ≠ 0)
  let Y₁ := fillSelectedColumnsRat Y S f
  have hpaid : ∀ g, q g ≠ 0 →
      (∑ a : Fin n, Y₁ a g) = 1 := by
    intro g hq
    exact fillSelectedColumnsRat_selected_full
      Y S f g (by simp [S, hq])
  have hprice :=
    fillMissingColumnsRat_price_preserved Y₁ q hpaid i
  have hpriceReal := congrArg (fun z : ℚ => (z : ℝ)) hprice
  have hselect := fillSelectedColumnsRat_price_le
    Y q S f M hcol hq0 hqM hM i
  have hsame :
      (∑ g : Fin n, (q g : ℝ) *
        (fillSourceColumnsRat Y q f i g : ℝ)) =
      ∑ g : Fin n, (q g : ℝ) * (Y₁ i g : ℝ) := by
    simpa [fillSourceColumnsRat, Y₁, S,
      Rat.cast_sum, Rat.cast_mul] using hpriceReal
  rw [hsame]
  exact hselect

end RationalColumnFill
end FairDivision.FE.Hardness
