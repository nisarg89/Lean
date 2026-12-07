import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryOnesRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLPUtilityRAM
import Lax109476Proofs.RamRationalScalars
import Lax808846Proofs.Frame
import Mathlib.Tactic

/-!
# Named rational vector totals using the existing dot-product program

Every total in the recovery budgets is a dot product with the same
ones vector.  The result is retained in a named scalar triple while
all physical input arrays remain unchanged.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RecoveryVectorSumRAM

open RecoveryBudgetMatrixForm
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RamDotProduct
open Lax109476Proofs.RationalArithmeticBounds

/-- One fixed dot product followed by an exact scalar save. -/
def sumVector (source name : String) : Com :=
  .seq (dotProduct source "fe.recovery.ones")
    (.seq RationalCommonLP.utilityDotToResult (save name))

/-- The vector total is computed by the borrowed dot-product routine. -/
theorem sumVector_spec {n H : ℕ}
    (v : Fin n → ℚ) (source name : String) (B : ℕ)
    (hH : 1 ≤ H) (hv : ∀ i, Height (v i) H)
    (hnB : n < B)
    (hArithmetic : 2 * (cap n H) ^ 2 + 3 < B)
    (hName : ∀ s ∈ [".s", ".n", ".d"],
      ∀ t ∈ [".s", ".n", ".d"], name ++ s ≠ "rat" ++ t) :
    Spec B
      (fun σ => Represents source (List.ofFn v) σ ∧
        Represents "fe.recovery.ones" (List.ofFn (ones n)) σ ∧
        σ.vars "vec.n" = n)
      (sumVector source name)
      (fun σ τ => Value name (∑ i : Fin n, v i) τ ∧
        τ.arrs = σ.arrs)
      (((144 * (cap n H).size + 210 + 4) * n + 12) + 12) := by
  have hB : 1 < B := by nlinarith
  have hCapB : cap n H < B := by nlinarith
  have hOnes : ∀ i : Fin n, Height (ones n i) H := by
    intro i
    exact height_nat 1 H hH hH
  have hTotalHeight : Height (∑ i : Fin n, v i) (cap n H) := by
    have h := prefix_height (List.ofFn v) (List.ofFn (ones n))
      n H n hH (by simp) (by simp) le_rfl
      (by intro q hq; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq; exact hv i)
      (by intro q hq; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq; exact hOnes i)
    simpa [prefix_ofFn, ones] using h
  intro σ hσ
  obtain ⟨υ, hDot, hDotValue, _, _, _, _⟩ :=
    (dotProduct_spec B n H source "fe.recovery.ones"
      (List.ofFn v) (List.ofFn (ones n))
      (by simp) (by simp) hH
      (by intro q hq; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq; exact hv i)
      (by intro q hq; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq; exact hOnes i)
      hnB hArithmetic) σ hσ
  have hTotal : DotOutput (∑ i : Fin n, v i) υ := by
    simpa [prefix_ofFn, ones] using hDotValue
  obtain ⟨θ, hResult, hFraction⟩ :=
    (RationalCommonLP.utilityDotToResult_spec (∑ i : Fin n, v i)
      B (cap n H) hB hCapB hTotalHeight) υ hTotal
  obtain ⟨τ, hSave, hValue⟩ :=
    (save_spec B name (∑ i : Fin n, v i) hB
      (hTotalHeight.1.trans_lt hCapB)
      (hTotalHeight.2.trans_lt hCapB) hName) θ hFraction
  have hRun : Run B (sumVector source name) σ τ
      (((144 * (cap n H).size + 210 + 4) * n + 12) + 12) := by
    simpa [sumVector, Nat.add_assoc] using hDot.seq (hResult.seq hSave)
  refine ⟨τ, hRun, hValue, ?_⟩
  funext a
  have noWrites : (sumVector source name).warrs = [] := rfl
  exact hRun.frame_arr a (by rw [noWrites]; simp)

end RecoveryVectorSumRAM
end FairDivision.FE.Hardness
