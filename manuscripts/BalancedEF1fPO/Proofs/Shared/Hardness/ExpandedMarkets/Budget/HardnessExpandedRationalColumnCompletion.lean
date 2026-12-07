import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalMissingFillComplete
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalPathMoveBasic
import Mathlib.Tactic

/-!
# Complete rational zero-price column fill

The FE recovery's rank-one stage has an exact rational output even when
the total row shortfall is zero. The latter case already has full
columns, so the formula leaves the matrix unchanged. This module
packages the column, support, monotonicity, and row-surplus contracts
needed by the following rational row correction.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalColumnFill

open RationalPathMove

/-- The explicit rational rank-one formula has unit columns. -/
theorem fillMissingColumnsRat_unitColumns {n : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (hcol : ∀ g, (∑ i : Fin n, Y i g) ≤ 1)
    (g : Fin n) :
    (∑ i : Fin n, fillMissingColumnsRat Y i g) = 1 := by
  let D : ℚ := ∑ i : Fin n, rowShortfallRat Y i
  have hD0 : 0 ≤ D :=
    Finset.sum_nonneg (fun i _ => rowShortfallRat_nonneg Y i)
  rcases lt_or_eq_of_le hD0 with hDpos | hDzero
  · exact fillMissingColumnsRat_columnSum Y g hDpos
  · have hD : D = 0 := hDzero.symm
    have hC :
        (∑ h : Fin n, columnShortfallRat Y h) = 0 := by
      have hle := sum_columnShortfallRat_le_rowShortfallRat Y
      change (∑ h : Fin n, columnShortfallRat Y h) ≤ D at hle
      have hnonneg :
          0 ≤ ∑ h : Fin n, columnShortfallRat Y h :=
        Finset.sum_nonneg
          (fun h _ => columnShortfallRat_nonneg Y hcol h)
      exact le_antisymm (by simpa [hD] using hle) hnonneg
    have hg : columnShortfallRat Y g = 0 := by
      have hzero :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun h _ => columnShortfallRat_nonneg Y hcol h)).mp hC
      exact hzero g (Finset.mem_univ g)
    have hfull : (∑ i : Fin n, Y i g) = 1 := by
      unfold columnShortfallRat at hg
      linarith
    simpa [fillMissingColumnsRat, hg]
      using hfull

/-- Column completion has all rational properties needed to seed the
matched row-balancing stage. -/
theorem fillMissingColumnsRat_spec {n : ℕ}
    (E : Fin n → Fin n → Prop)
    (Y : Fin n → Fin n → ℚ)
    (hY : ∀ i g, 0 ≤ Y i g)
    (hcol : ∀ g, (∑ i : Fin n, Y i g) ≤ 1)
    (hSupport : SupportedOnRat E Y)
    (hMissingAllowed : ∀ i g,
      0 < columnShortfallRat Y g → E i g) :
    IsColumnStochasticRat (fillMissingColumnsRat Y) ∧
      SupportedOnRat E (fillMissingColumnsRat Y) ∧
      (∀ i g, Y i g ≤ fillMissingColumnsRat Y i g) ∧
      (∀ i, rowSurplusRat (fillMissingColumnsRat Y) i ≤
        rowSurplusRat Y i) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i g
    exact fillMissingColumnsRat_nonneg Y hY hcol i g
  · intro g
    exact fillMissingColumnsRat_unitColumns Y hcol g
  · intro i g hnew
    exact fillMissingColumnsRat_supported E Y hSupport
      hMissingAllowed hcol i g hnew
  · intro i g
    exact fillMissingColumnsRat_mono Y hcol i g
  · intro i
    exact fillMissingColumnsRat_rowSurplus_le Y hcol i

end RationalColumnFill
end FairDivision.FE.Hardness
