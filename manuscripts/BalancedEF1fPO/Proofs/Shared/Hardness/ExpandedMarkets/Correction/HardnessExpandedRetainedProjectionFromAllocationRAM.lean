import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRetainedProjectionMatrixRAM
import ArithmeticPrograms.Rational.RamStoredRationalInverse
import Lax109476Proofs.RamZeroArray
import Lax109476Proofs.RamFrame
import Mathlib.Tactic

/-!
# Complete retained projection from the physical copied allocation

The program calculates all projection dimensions from the public source
size, copy count, and interpolation parameter. It creates the reciprocal
copy count, initializes the target matrix, and fills it with the exact
retained source mass from the manuscript. No projected coordinates or
projection sums occur among its semantic inputs.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RetainedProjectionFromAllocationRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RamFrame
open Lax109476Proofs.RationalArithmeticBounds

/-- Numeric parameters calculated for the projection loops. -/
def Dimensions (n k T : ℕ) (σ : Env) : Prop :=
  σ.vars "fe.a" = expandedAgentCount n k T ∧
  σ.vars "fe.n" = n ∧ σ.vars "fe.n2" = n * n ∧ σ.vars "fe.k" = k ∧
  σ.vars "projection.rows" = ProjectionTermOrder.rows k T ∧
  σ.vars "projection.interp" = 2 * T - 1 ∧
  σ.vars "projection.original.end" = 2 * n * k ∧
  σ.vars "projection.count" = ProjectionTermOrder.count k T

/-- All scalar setup uses a fixed number of literal arithmetic instructions. -/
def prepareDimensionsRAM : Com :=
  .seq (.assign "projection.interp"
    (.sub (.mul (.lit 2) (.var "fe.T")) (.lit 1)))
    (.seq (.assign "projection.rows" (.add (.var "fe.k") (.var "projection.interp")))
      (.seq (.assign "projection.count" (.mul (.var "fe.k") (.var "projection.rows")))
        (.seq (.assign "projection.original.end"
          (.mul (.mul (.lit 2) (.var "fe.n")) (.var "fe.k")))
          (.seq (.assign "fe.n2" (.mul (.var "fe.n") (.var "fe.n")))
            (.seq (.assign "projection.k.s" (.lit 0))
              (.seq (.assign "projection.k.n" (.var "fe.k"))
                (.assign "projection.k.d" (.lit 1))))))))

/-- Calculated metadata and the exact rational copy-count scalar. -/
theorem prepareDimensionsRAM_spec (n k T B : ℕ)
    (hB : 2 < B)
    (hDim : ProjectionTermIndexRAM.DimensionBound n k T B)
    (hSourceDim : n * n + n + 1 < B)
    (hCount : ProjectionTermOrder.count k T < B)
    (hT : 2 * T + 1 < B) :
    Spec B
      (fun σ => σ.vars "fe.a" = expandedAgentCount n k T ∧
        σ.vars "fe.n" = n ∧ σ.vars "fe.k" = k ∧ σ.vars "fe.T" = T)
      prepareDimensionsRAM
      (fun σ τ => Dimensions n k T τ ∧ Value "projection.k" (k : ℚ) τ ∧
        τ.arrs = σ.arrs) 30 := by
  intro σ hσ
  run_vcg
  all_goals simp_all [prepareDimensionsRAM, Dimensions,
    ProjectionTermIndexRAM.DimensionBound,
    ProjectionTermOrder.rows, ProjectionTermOrder.count,
    Value, Lax109476Proofs.RamRational.fractionValue,
    Bop.apply_add, Bop.apply_sub, Bop.apply_mul]
  all_goals first | omega | nlinarith | aesop

/-- Actual source-data preparation followed by the full matrix loop. -/
def program : Com :=
  .seq prepareDimensionsRAM
    (.seq (FairDivision.Optimization.RamStoredRationalInverse.invertStored
      "projection.k" "projection.inverse")
      (.seq (.assign "vec.n" (.var "fe.n2"))
        (.seq (Lax109476Proofs.RamZeroArray.zeroRationalArray "fe.recovery.Y")
          RetainedProjectionMatrixRAM.program)))

def programCost (n k T H : ℕ) : ℕ :=
  30 + (36 * (k + 1).size + 52) + 2 + (33 * (n * n) + 18) +
    RetainedProjectionMatrixRAM.programCost n k T H

set_option maxHeartbeats 1000000 in
/-- The complete physical projection produces precisely the rational
retained matrix used by the market-recovery correctness theorem. -/
theorem program_spec {n k T d H : ℕ}
    (hn : 0 < n) (hk : 0 < k)
    (u : Fin n → Fin n → ℚ) (q : Fin n → ℚ)
    (x : Fin (expandedAgentCount n k T) → Fin (expandedAgentCount n k T) → ℚ)
    (B : ℕ) (hH : 1 ≤ H) (hx : ∀ a j, Height (x a j) H)
    (hDim : ProjectionTermIndexRAM.DimensionBound n k T B)
    (hSourceDim : n * n + n + 1 < B)
    (hCount : ProjectionTermOrder.count k T < B) (hT : 2 * T + 1 < B)
    (hSumWidth : 2 * (ProjectionSumRAM.operandHeight k T H) ^ 2 + 3 < B)
    (hProductWidth : 2 * (ProjectionEntryRAM.operandHeight k T H) ^ 2 + 3 < B) :
    Spec B
      (fun σ => Represents "fe.recovery.x" (RationalMatrixRows.flat x) σ ∧
        σ.arrs "fe.allowed" = SupportCorrectionLP.allowedWordArray (sourceAllowedBool u q) ∧
        (σ.arrs "fe.recovery.Y.s").length = n * n ∧
        (σ.arrs "fe.recovery.Y.n").length = n * n ∧
        (σ.arrs "fe.recovery.Y.d").length = n * n ∧
        σ.vars "fe.a" = expandedAgentCount n k T ∧
        σ.vars "fe.n" = n ∧ σ.vars "fe.k" = k ∧ σ.vars "fe.T" = T)
      program
      (fun _ τ => Represents "fe.recovery.Y"
          (RationalMatrixRows.flat (expandedRetainedSourceMassRat (d := d) u q x)) τ ∧
        Represents "fe.recovery.x" (RationalMatrixRows.flat x) τ ∧
        τ.arrs "fe.allowed" = SupportCorrectionLP.allowedWordArray (sourceAllowedBool u q) ∧
        Dimensions n k T τ)
      (programCost n k T H) := by
  have hB : 1 < B := by nlinarith
  have hKB : k + 1 < B := by
    dsimp [ProjectionTermIndexRAM.DimensionBound] at hDim
    omega
  have hB2 : 2 < B := by have := Nat.mul_pos hn hn; omega
  intro σ ⟨hX, hAllowed, hYS, hYN, hYD, hA, hN, hK, hTσ⟩
  obtain ⟨υ, hSetup, hDimensions, hStoredK, _⟩ :=
    (prepareDimensionsRAM_spec n k T B hB2 hDim hSourceDim hCount hT)
      σ ⟨hA, hN, hK, hTσ⟩
  obtain ⟨η, hInvert, hInverse⟩ :=
    (FairDivision.Optimization.RamStoredRationalInverse.invertStored_spec
      B (k + 1) "projection.k" "projection.inverse" (k : ℚ) hB hKB
      (height_nat k (k + 1) (by omega) (by omega))
      (by simp [Lax109476Proofs.RamCopy.Disjoint, Lax109476Proofs.RamCopy.suffixes]) (by decide))
      υ hStoredK
  let θ := η.setVar "vec.n" (n * n)
  have hN2η : η.vars "fe.n2" = n * n :=
    (hInvert.frame_var "fe.n2" (by decide)).trans hDimensions.2.2.1
  have hSet : Run B (.assign "vec.n" (.var "fe.n2")) η θ 2 := by
    simpa [θ, hN2η] using Run.assign
      (evalB_var (B := B) (σ := η) (x := "fe.n2") (hN2η ▸ (by omega : n * n < B)))
  have hBeforeZero := hSetup.seq (hInvert.seq hSet)
  have hBeforeArrays : θ.arrs = σ.arrs := hBeforeZero.frame_arrs_eqOn rfl
  obtain ⟨ρ, hZero, hCleared, _, _⟩ :=
    (Lax109476Proofs.RamZeroArray.zeroRationalArray_spec B (n * n) "fe.recovery.Y"
      (by omega) hB) θ
      ⟨by simpa [String.reduceAppend, hBeforeArrays] using hYS,
        by simpa [String.reduceAppend, hBeforeArrays] using hYN,
        by simpa [String.reduceAppend, hBeforeArrays] using hYD, by simp [θ]⟩
  have hAfterSetup := hInvert.seq (hSet.seq hZero)
  have hPrefix := hSetup.seq hAfterSetup
  have hDataρ : Represents "fe.recovery.x" (RationalMatrixRows.flat x) ρ := by
    simpa only [Represents, String.reduceAppend,
      hPrefix.frame_arr "fe.recovery.x.s" (by decide),
      hPrefix.frame_arr "fe.recovery.x.n" (by decide),
      hPrefix.frame_arr "fe.recovery.x.d" (by decide)] using hX
  have hAllowedρ := (hPrefix.frame_arr "fe.allowed" (by decide)).trans hAllowed
  have hInverseρ : Value "projection.inverse" (k : ℚ)⁻¹ ρ := by
    have hKeep := hSet.seq hZero
    simpa only [Value, String.reduceAppend, hKeep.frame_var "projection.inverse.s" (by decide),
      hKeep.frame_var "projection.inverse.n" (by decide),
      hKeep.frame_var "projection.inverse.d" (by decide)] using hInverse
  have hDimsρ : Dimensions n k T ρ := by
    simpa only [Dimensions, hAfterSetup.frame_var "fe.a" (by decide),
      hAfterSetup.frame_var "fe.n" (by decide), hAfterSetup.frame_var "fe.n2" (by decide),
      hAfterSetup.frame_var "fe.k" (by decide), hAfterSetup.frame_var "projection.rows" (by decide),
      hAfterSetup.frame_var "projection.interp" (by decide),
      hAfterSetup.frame_var "projection.original.end" (by decide),
      hAfterSetup.frame_var "projection.count" (by decide)] using hDimensions
  have hSourceρ : RetainedProjectionMatrixRAM.Source u q x ρ :=
    ⟨hDataρ, hAllowedρ, hInverseρ, hDimsρ⟩
  have hMatrix := RetainedProjectionMatrixRAM.program_spec (d := d)
    hn hk u q x B hH hx hDim hSourceDim hCount hSumWidth hProductWidth
  obtain ⟨τ, hDone, ⟨hDataτ, hAllowedτ, _, hDimsτ⟩, hResult⟩ := hMatrix ρ ⟨hSourceρ, hCleared⟩
  refine ⟨τ, ?_, hResult, hDataτ, hAllowedτ, hDimsτ⟩
  convert hSetup.seq (hInvert.seq (hSet.seq (hZero.seq hDone))) using 1 <;>
    simp only [program, programCost] <;> omega

end RetainedProjectionFromAllocationRAM
end FairDivision.FE.Hardness
