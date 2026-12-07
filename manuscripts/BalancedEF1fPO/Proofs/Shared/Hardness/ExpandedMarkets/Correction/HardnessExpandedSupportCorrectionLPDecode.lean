import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedSupportCorrectionLPRows
import Mathlib.Tactic

/-!
# Decode a feasible LP point into a supported source allocation

Every feasible primal vector of the correction LP directly contains a
nonnegative doubly stochastic matrix. The slack rows certify its
entrywise distance and the forbidden-edge rows certify source support.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SupportCorrectionLP

open Lax109476.LinearProgram
open FairDivision.Finite
open RationalPathMove

/-- A feasible exact LP primal point is a rational supported correction
within the stated rational distance budget. -/
theorem corrected_of_primalFeasible {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (Y : Fin n → Fin n → ℚ)
    (budget : ℚ)
    (x : Fin (Fintype.card (Variable n)) → ℚ)
    (hx : PrimalFeasible (program allowed Y budget) x) :
    IsColumnStochasticRat (corrected x) ∧
      (∀ i, rowMassRat (corrected x) i = 1) ∧
      SupportedOnRat (fun i g => allowed i g = true)
        (corrected x) ∧
      (∑ i : Fin n, ∑ g : Fin n,
        |corrected x i g - Y i g|) ≤ budget := by
  classical
  have hnonneg : ∀ i g, 0 ≤ corrected x i g := by
    intro i g
    exact hx.1 ((varEquiv n) (.inl (i, g)))
  have hslack : ∀ i g, 0 ≤ slack x i g := by
    intro i g
    exact hx.1 ((varEquiv n) (.inr (i, g)))
  have hcol : ∀ g, (∑ i : Fin n, corrected x i g) = 1 := by
    intro g
    have hu := hx.2 ((rowEquiv n) (.inl (g, 0)))
    have hl := hx.2 ((rowEquiv n) (.inl (g, 1)))
    have hu' : (∑ i : Fin n, corrected x i g) ≤ 1 := by
      rw [rowValue_program_eq_native, columnUpperRow] at hu
      simpa [program, bound] using hu
    have hl' : -(∑ i : Fin n, corrected x i g) ≤ -1 := by
      rw [rowValue_program_eq_native, columnLowerRow] at hl
      simpa [program, bound] using hl
    linarith
  have hrow : ∀ i, rowMassRat (corrected x) i = 1 := by
    intro i
    have hu := hx.2 ((rowEquiv n) (.inl (i, 2)))
    have hl := hx.2 ((rowEquiv n) (.inl (i, 3)))
    have hu' : (∑ g : Fin n, corrected x i g) ≤ 1 := by
      rw [rowValue_program_eq_native, rowUpperRow] at hu
      simpa [program, bound] using hu
    have hl' : -(∑ g : Fin n, corrected x i g) ≤ -1 := by
      rw [rowValue_program_eq_native, rowLowerRow] at hl
      simpa [program, bound] using hl
    change (∑ g : Fin n, corrected x i g) = 1
    exact le_antisymm hu' (by linarith)
  have hsupport : SupportedOnRat
      (fun i g => allowed i g = true)
        (corrected x) := by
    intro i g hentry
    by_cases hallowed : allowed i g = true
    · exact hallowed
    · have hb : allowed i g = false :=
        Bool.eq_false_iff.mpr hallowed
      have hr := hx.2
        ((rowEquiv n) (.inr (.inl ((i, g), 0))))
      have hle : corrected x i g ≤ 0 := by
        rw [rowValue_program_eq_native, supportRow] at hr
        simpa [program, bound, hb] using hr
      exact False.elim
        (hentry (le_antisymm hle (hnonneg i g)))
  have habs : ∀ i g,
      |corrected x i g - Y i g| ≤ slack x i g := by
    intro i g
    have hp := hx.2
      ((rowEquiv n) (.inr (.inl ((i, g), 1))))
    have hm := hx.2
      ((rowEquiv n) (.inr (.inl ((i, g), 2))))
    have hp' : corrected x i g - slack x i g ≤ Y i g := by
      rw [rowValue_program_eq_native, positiveErrorRow] at hp
      simpa [program, bound] using hp
    have hm' : -corrected x i g - slack x i g ≤ -Y i g := by
      rw [rowValue_program_eq_native, negativeErrorRow] at hm
      simpa [program, bound] using hm
    apply abs_le.mpr
    constructor <;> linarith
  have htotal := hx.2 ((rowEquiv n) (.inr (.inr ())))
  have hbudget :
      (∑ i : Fin n, ∑ g : Fin n, slack x i g) ≤ budget := by
    rw [rowValue_program_eq_native, totalDistanceRow] at htotal
    simpa [program, bound] using htotal
  refine ⟨⟨hnonneg, hcol⟩, hrow, hsupport, ?_⟩
  exact (Finset.sum_le_sum (fun i _ =>
    Finset.sum_le_sum (fun g _ => habs i g))).trans hbudget

end SupportCorrectionLP
end FairDivision.FE.Hardness
