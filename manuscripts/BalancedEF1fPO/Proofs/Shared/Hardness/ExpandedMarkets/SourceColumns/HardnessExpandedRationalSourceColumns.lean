import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalSelectedFillBudget
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalMatchingCorrection
import Mathlib.Tactic

/-!
# Rational two-stage source-column completion

The manuscript fills positive-price columns at their matching owners,
then allocates remaining zero-price column mass in proportion to row
shortfalls. Both operations are explicit rational formulas.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalColumnFill

open FairDivision.Finite
open RationalPathMove

/-- Rational two-stage column completion with support and surplus
accounting. The support relation is exactly zero price or positive
source utility. -/
theorem fillSourceColumnsRat_spec {n : ℕ}
    (u : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ)
    (Y : Fin n → Fin n → ℚ)
    (f : Fin n → Fin n)
    (hY : ∀ i g, 0 ≤ Y i g)
    (hcol : ∀ g, (∑ i : Fin n, Y i g) ≤ 1)
    (hSupport : SupportedOnRat
      (fun i g => q g = 0 ∨ 0 < u i g) Y)
    (hfAllowed : ∀ g, q g = 0 ∨ 0 < u (f g) g) :
    let Yfull := fillSourceColumnsRat Y q f
    IsColumnStochasticRat Yfull ∧
      SupportedOnRat
        (fun i g => q g = 0 ∨ 0 < u i g) Yfull ∧
      (∀ i g, Y i g ≤ Yfull i g) ∧
      (∑ i : Fin n,
        rowSurplus (fun a g => (Yfull a g : ℝ)) i) ≤
        (∑ i : Fin n,
          rowSurplus (fun a g => (Y a g : ℝ)) i) +
          (∑ g ∈ Finset.univ.filter (fun g : Fin n => q g ≠ 0),
            columnShortfall (fun a h => (Y a h : ℝ)) g) ∧
      (∀ i, (∑ g : Fin n, q g * Yfull i g) =
        ∑ g : Fin n,
          q g * fillSelectedColumnsRat Y
            (Finset.univ.filter (fun g : Fin n => q g ≠ 0))
            f i g) := by
  classical
  let S : Finset (Fin n) :=
    Finset.univ.filter (fun g => q g ≠ 0)
  let Y₁ := fillSelectedColumnsRat Y S f
  let Yfull := fillMissingColumnsRat Y₁
  have howner : ∀ g ∈ S,
      q g = 0 ∨ 0 < u (f g) g := by
    intro g _
    exact hfAllowed g
  have hY₁nonneg : ∀ i g, 0 ≤ Y₁ i g := by
    intro i g
    exact fillSelectedColumnsRat_nonneg
      Y S f hY hcol i g
  have hY₁col : ∀ g, (∑ i : Fin n, Y₁ i g) ≤ 1 := by
    intro g
    rw [fillSelectedColumnsRat_column_sum]
    by_cases hg : g ∈ S
    · simp [hg, columnShortfallRat]
    · simpa [hg] using hcol g
  have hY₁support : SupportedOnRat
      (fun i g => q g = 0 ∨ 0 < u i g) Y₁ := by
    intro i g hentry
    exact fillSelectedColumnsRat_supported
      (fun i g => q g = 0 ∨ 0 < u i g)
      Y S f hSupport howner i g hentry
  have hpaid : ∀ g, q g ≠ 0 →
      (∑ i : Fin n, Y₁ i g) = 1 := by
    intro g hq
    exact fillSelectedColumnsRat_selected_full
      Y S f g (by simp [S, hq])
  have hmissing : ∀ i g,
      0 < columnShortfallRat Y₁ g →
        q g = 0 ∨ 0 < u i g := by
    intro i g hshort
    by_cases hq : q g = 0
    · exact Or.inl hq
    · have hfull := hpaid g hq
      have hzero : columnShortfallRat Y₁ g = 0 := by
        unfold columnShortfallRat
        rw [hfull]
        ring
      exact False.elim (by linarith)
  obtain ⟨hYfull, hYfullsupport, hYfullmono,
      hYfullsurplus⟩ :=
    fillMissingColumnsRat_spec
      (fun i g => q g = 0 ∨ 0 < u i g)
      Y₁ hY₁nonneg hY₁col hY₁support hmissing
  have hY₁surplus :=
    fillSelectedColumnsRat_real_surplus_le Y S f hcol
  have hsurplus :
      (∑ i : Fin n,
        rowSurplus (fun a g => (Yfull a g : ℝ)) i) ≤
      (∑ i : Fin n,
        rowSurplus (fun a g => (Y a g : ℝ)) i) +
      (∑ g ∈ S,
        columnShortfall (fun a h => (Y a h : ℝ)) g) := by
    have hpoint : ∀ i,
        rowSurplus (fun a g => (Yfull a g : ℝ)) i ≤
          rowSurplus (fun a g => (Y₁ a g : ℝ)) i := by
      intro i
      have hrat := hYfullsurplus i
      rw [← rowSurplusRat_cast Yfull i,
        ← rowSurplusRat_cast Y₁ i]
      exact_mod_cast hrat
    calc
      _ ≤ ∑ i : Fin n,
          rowSurplus (fun a g => (Y₁ a g : ℝ)) i := by
            apply Finset.sum_le_sum
            intro i _
            exact hpoint i
      _ ≤ _ := hY₁surplus
  have hmono : ∀ i g, Y i g ≤ Yfull i g := by
    intro i g
    exact (fillSelectedColumnsRat_mono Y S f hcol i g).trans
      (hYfullmono i g)
  have hprice : ∀ i,
      (∑ g : Fin n, q g * Yfull i g) =
        ∑ g : Fin n, q g * Y₁ i g := by
    intro i
    exact fillMissingColumnsRat_price_preserved Y₁ q hpaid i
  exact ⟨hYfull, hYfullsupport, hmono,
    hsurplus, hprice⟩

end RationalColumnFill
end FairDivision.FE.Hardness
