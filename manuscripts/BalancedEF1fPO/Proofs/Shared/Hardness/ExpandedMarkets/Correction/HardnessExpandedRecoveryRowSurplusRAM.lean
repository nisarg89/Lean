import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryBudgetMatrixForm
import Lax109476Proofs.RamFractionInterface
import Lax808846Proofs.Tactic
import Lax808846Proofs.Frame
import Mathlib.Tactic

/-!
# Canonical rational row-surplus arithmetic

A row surplus is the positive part of its mass minus one.  The
subtraction is the imported exact rational primitive.  Taking the
positive part only reads the canonical sign bit and replaces a
negative result by the canonical zero triple.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RecoveryRowSurplusRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamFractionInterface
open Lax109476Proofs.RationalArithmeticBounds

/-- Keep a nonnegative rational; replace a negative rational by zero. -/
def positivePartRAM : Com :=
  .ite (.eq (.var "rat.s") (.lit 1))
    (.seq (.assign "rat.s" (.lit 0))
      (.seq (.assign "rat.n" (.lit 0))
        (.assign "rat.d" (.lit 1))))
    .skip

/-- A sign bit of one is also permitted for zero; both branches still
return the exact positive part. -/
theorem positivePartRAM_spec (q : ℚ) (B : ℕ) (hB : 1 < B) :
    Spec B (FractionOutput q) positivePartRAM
      (fun _ τ => FractionOutput (max q 0) τ) 12 := by
  intro σ hσ
  have hsB : σ.vars "rat.s" < B := hσ.2.2.2.trans_lt hB
  by_cases hneg : σ.vars "rat.s" = 1
  · have hq : q ≤ 0 := by
      rw [← hσ.1]
      simp only [fractionValue, hneg, if_pos, neg_div]
      exact neg_nonpos.mpr (div_nonneg (by positivity) (by positivity))
    have hmax : max q 0 = 0 := max_eq_right hq
    run_vcg
    all_goals simp_all [positivePartRAM, FractionOutput, fractionValue, hmax]
    all_goals omega
  · have hq : 0 ≤ q := by
      rw [← hσ.1]
      simp only [fractionValue, hneg, if_neg]
      exact div_nonneg (by positivity) (by positivity)
    have hmax : max q 0 = q := max_eq_left hq
    have hTest : (Cond.eq (.var "rat.s") (.lit 1)).evalB B σ = some false := by
      simpa [hneg] using evalB_condEq (evalB_var (B := B) (σ := σ) (x := "rat.s") hsB)
        (evalB_lit (B := B) hB)
    exact ⟨σ, (Run.ite_false hTest Run.skip).mono (by decide), by simpa only [hmax] using hσ⟩

/-- The canonical literal one in the right arithmetic registers. -/
def rightOneRAM : Com :=
  .seq (.assign "right.s" (.lit 0))
    (.seq (.assign "right.n" (.lit 1))
      (.assign "right.d" (.lit 1)))

theorem rightOneRAM_spec (B : ℕ) (hB : 1 < B) :
    Spec B (fun _ => True) rightOneRAM
      (fun _ τ => RightValue 1 τ) 6 := by
  intro σ _
  run_vcg
  all_goals simp_all [rightOneRAM, RightValue, fractionValue]

/-- Exact `max (mass - 1) 0` from a canonical rational result. -/
def rowSurplusFromResultRAM : Com :=
  .seq resultToLeft
    (.seq rightOneRAM
      (.seq subtractFraction positivePartRAM))

theorem rowSurplusFromResultRAM_spec
    (mass : ℚ) (B H : ℕ)
    (hH : 1 ≤ H)
    (hArithmetic : 2 * H ^ 2 + 3 < B)
    (hmass : Height mass H) :
    Spec B (FractionOutput mass) rowSurplusFromResultRAM
      (fun _ τ => FractionOutput (max (mass - 1) 0) τ)
      (72 * H.size + 124) := by
  have hB : 1 < B := by nlinarith
  have hHB : H < B := by nlinarith
  have hOne : Height (1 : ℚ) H := height_nat 1 H hH hH
  intro σ hσ
  obtain ⟨υ, hLeft, hLeftValue⟩ :=
    (resultToLeft_spec B mass hB
      (hmass.1.trans_lt hHB) (hmass.2.trans_lt hHB)) σ hσ
  obtain ⟨θ, hOneRun, hRightValue⟩ :=
    (rightOneRAM_spec B hB) υ trivial
  have hLeftθ : LeftValue mass θ := by
    simpa only [LeftValue,
      hOneRun.frame_var "left.s" (by decide),
      hOneRun.frame_var "left.n" (by decide),
      hOneRun.frame_var "left.d" (by decide)] using hLeftValue
  obtain ⟨ξ, hSubtract, hDifference⟩ :=
    (subtract_spec B H mass 1 hArithmetic hmass hOne)
      θ ⟨hLeftθ, hRightValue⟩
  obtain ⟨τ, hPositive, hSurplus⟩ :=
    (positivePartRAM_spec (mass - 1) B hB) ξ hDifference
  refine ⟨τ, ?_, hSurplus⟩
  have hCost : 6 + (6 + ((72 * H.size + 100) + 12)) = 72 * H.size + 124 := by omega
  simpa only [rowSurplusFromResultRAM, hCost] using
    hLeft.seq (hOneRun.seq (hSubtract.seq hPositive))

/-- Height of the stored row-surplus result from a bounded row mass. -/
theorem rowSurplus_height (mass : ℚ) (H : ℕ)
    (hH : 1 ≤ H) (hmass : Height mass H) :
    Height (max (mass - 1) 0) (2 * H) := by
  have hOne : Height (1 : ℚ) 1 := height_nat 1 1 (by decide) (by decide)
  have hDifference : Height (mass - 1) (2 * H) := by
    simpa using height_sub mass 1 H 1 hmass hOne
  by_cases h : mass - 1 ≤ 0
  · have hZero : Height (0 : ℚ) (2 * H) := by
      norm_num [Height]
      omega
    simpa [max_eq_right h] using hZero
  · have hpos : 0 ≤ mass - 1 := le_of_lt (lt_of_not_ge h)
    simpa [max_eq_left hpos] using hDifference

end RecoveryRowSurplusRAM
end FairDivision.FE.Hardness
