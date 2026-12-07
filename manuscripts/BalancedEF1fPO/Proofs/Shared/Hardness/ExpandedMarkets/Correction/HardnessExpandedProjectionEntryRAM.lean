import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedProjectionSumRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryScalarArrayRAM
import ArithmeticPrograms.Rational.RamStoredRationalProduct
import Lax109476Proofs.RamFrame
import Mathlib.Tactic

/-!
# Divide a calculated projection block by its copy count

The block sum is produced by the preceding physical loop. The copy
count's reciprocal is prepared once for the entire projection. One
existing stored-product call then performs the manuscript's final
rational division and returns the projected entry for array storage.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ProjectionEntryRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RamFrame
open Lax109476Proofs.RationalArithmeticBounds

/-- One common height for the sum and reciprocal copy count. -/
def operandHeight (k T H : ℕ) : ℕ :=
  max ((2 * H) ^ ProjectionTermOrder.count k T) (k + 1)

def entryHeight (k T H : ℕ) : ℕ := operandHeight k T H * operandHeight k T H

/-- The physical projection has the literal paper value and an explicit height. -/
theorem projected_height {n k T d H : ℕ}
    (x : Fin (expandedAgentCount n k T) → Fin (expandedAgentCount n k T) → ℚ)
    (i g : Fin n) (hH : 1 ≤ H) (hx : ∀ a j, Height (x a j) H) :
    Height (expandedProjectedSourceMassRat (d := d) x i g) (entryHeight k T H) := by
  have hSum := ProjectionTermOrder.prefix_height (d := d) x i g hH hx
    (ProjectionTermOrder.count k T) le_rfl
  rw [ProjectionTermOrder.prefix_done] at hSum
  have hK : Height (k : ℚ) (k + 1) := height_nat k (k + 1) (by omega) (by omega)
  rw [ProjectionTermOrder.projected_eq_sum_terms]
  exact height_div _ _ (operandHeight k T H) (operandHeight k T H)
    (height_mono _ hSum (Nat.le_max_left _ _))
    (height_mono _ hK (Nat.le_max_right _ _))

/-- The sum is calculated before its division is performed. -/
def program : Com :=
  .seq ProjectionSumRAM.program
    (.seq (FairDivision.Optimization.RamStoredRationalProduct.multiplyStored
      "projection.total" "projection.inverse" "projection.entry")
      (RecoveryScalarArrayRAM.scalarToResult "projection.entry"))

def programCost (k T H : ℕ) : ℕ :=
  ProjectionSumRAM.programCost k T H + (72 * (operandHeight k T H).size + 82) + 6

/-- One exact projected allocation entry, with no sum or entry value
supplied as part of the starting state. -/
theorem program_spec {n k T d H : ℕ}
    (hk : 0 < k)
    (x : Fin (expandedAgentCount n k T) → Fin (expandedAgentCount n k T) → ℚ)
    (i g : Fin n) (B : ℕ) (hH : 1 ≤ H)
    (hx : ∀ a j, Height (x a j) H)
    (hDim : ProjectionTermIndexRAM.DimensionBound n k T B)
    (hCount : ProjectionTermOrder.count k T < B)
    (hSumWidth : 2 * (ProjectionSumRAM.operandHeight k T H) ^ 2 + 3 < B)
    (hProductWidth : 2 * (operandHeight k T H) ^ 2 + 3 < B) :
    Spec B
      (fun σ => Represents "fe.recovery.x" (RationalMatrixRows.flat x) σ ∧
        ProjectionTermIndexRAM.Context (k := k) (T := T) i g σ ∧
        σ.vars "projection.count" = ProjectionTermOrder.count k T ∧
        Value "projection.inverse" (k : ℚ)⁻¹ σ)
      program
      (fun σ τ => Lax109476Proofs.RamRational.FractionOutput
          (expandedProjectedSourceMassRat (d := d) x i g) τ ∧
        τ.arrs = σ.arrs ∧ ProjectionTermIndexRAM.Context (k := k) (T := T) i g τ ∧
        Value "projection.inverse" (k : ℚ)⁻¹ τ)
      (programCost k T H) := by
  have hB : 1 < B := by nlinarith
  have hProductB : entryHeight k T H < B := by
    dsimp [entryHeight]
    nlinarith
  have hSumHeight := ProjectionTermOrder.prefix_height (d := d) x i g hH hx
    (ProjectionTermOrder.count k T) le_rfl
  rw [ProjectionTermOrder.prefix_done] at hSumHeight
  have hSumHeight' := height_mono _ hSumHeight (Nat.le_max_left
    ((2 * H) ^ ProjectionTermOrder.count k T) (k + 1))
  have hK : Height (k : ℚ) (k + 1) := height_nat k (k + 1) (by omega) (by omega)
  have hInverseHeight := height_mono _ (height_inv (k : ℚ) (k + 1) hK)
    (Nat.le_max_right ((2 * H) ^ ProjectionTermOrder.count k T) (k + 1))
  intro σ ⟨hX, hContext, hCountσ, hInverseσ⟩
  obtain ⟨υ, hSumRun, hSumυ, hArraysυ, hContextυ⟩ :=
    ProjectionSumRAM.program_spec (d := d) hk x i g B hH hx hDim hCount hSumWidth
      σ ⟨hX, hContext, hCountσ⟩
  have hInverseυ : Value "projection.inverse" (k : ℚ)⁻¹ υ :=
    Lax109476Proofs.RamScalarFrame.value_frame hSumRun _ _ hInverseσ
      (by decide) (by decide) (by decide)
  obtain ⟨θ, hMulRun, hProductθ⟩ :=
    (FairDivision.Optimization.RamStoredRationalProduct.multiplyStored_spec
      B (operandHeight k T H) "projection.total" "projection.inverse" "projection.entry"
      (∑ t : Fin (ProjectionTermOrder.count k T), ProjectionTermOrder.term (d := d) x i g t)
      (k : ℚ)⁻¹ hProductWidth hSumHeight' hInverseHeight
      (by simp [Lax109476Proofs.RamCopy.Disjoint, Lax109476Proofs.RamCopy.suffixes])
      (by simp [Lax109476Proofs.RamCopy.Disjoint, Lax109476Proofs.RamCopy.suffixes])
      (by
        intro a ha
        simp at ha
        rcases ha with rfl | rfl | rfl <;> decide)
      (by
        intro a ha u hu
        simp at ha hu
        rcases ha with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl <;> decide))
      υ ⟨hSumυ, hInverseυ⟩
  have hEntryθ : Value "projection.entry" (expandedProjectedSourceMassRat (d := d) x i g) θ := by
    simpa only [ProjectionTermOrder.projected_eq_sum_terms, div_eq_mul_inv] using hProductθ
  obtain ⟨τ, hWriteRun, hResult⟩ :=
    (RecoveryScalarArrayRAM.scalarToResult_spec "projection.entry"
      (expandedProjectedSourceMassRat (d := d) x i g) B (entryHeight k T H)
      hB hProductB (projected_height x i g hH hx)
      (by simp [Lax109476Proofs.RamCopy.Disjoint, Lax109476Proofs.RamCopy.suffixes])) θ hEntryθ
  have hTail := hMulRun.seq hWriteRun
  have hContextτ : ProjectionTermIndexRAM.Context (k := k) (T := T) i g τ := by
    simpa only [ProjectionTermIndexRAM.Context,
      hTail.frame_var "fe.a" (by decide), hTail.frame_var "fe.n" (by decide),
      hTail.frame_var "fe.k" (by decide), hTail.frame_var "projection.rows" (by decide),
      hTail.frame_var "projection.interp" (by decide),
      hTail.frame_var "projection.original.end" (by decide),
      hTail.frame_var "fe.source.agent" (by decide), hTail.frame_var "fe.source.good" (by decide)]
      using hContextυ
  have hInverseτ : Value "projection.inverse" (k : ℚ)⁻¹ τ :=
    Lax109476Proofs.RamScalarFrame.value_frame hTail _ _ hInverseυ
      (by decide) (by decide) (by decide)
  refine ⟨τ, ?_, hResult, (hTail.frame_arrs_eqOn rfl).trans hArraysυ, hContextτ, hInverseτ⟩
  simpa [program, programCost, Nat.add_assoc] using hSumRun.seq hTail

end ProjectionEntryRAM
end FairDivision.FE.Hardness
