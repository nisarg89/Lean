import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerThresholdSeparateBankRAM
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPaperNumericSetupRAM
import Mathlib.Tactic

/-!
# Scalar handoff from the short threshold table to the full decoder

The threshold table and the full coordinate decoder use different
row strides and different starting gate cursors. These are two fixed
physical setup commands. In particular, the decoder does not silently
inherit the threshold table's stride or its final cursor.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerThresholdDecoderScalarHandoffRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open RAMArrayBankRename
open StrongSpernerThresholdSeparateBankRAM
open StrongSpernerUnaryOutputRowRAM
open StrongSpernerUnaryThresholdInteriorNumbers
open StrongSpernerDecoderOutputMapNumeric
open StrongSpernerDecoderBoolGateStoreRAM

private def v (s : String) : Expr := .var s
private def c (n : ℕ) : Expr := .lit n

/-- Prepare the scalar values required by the short threshold bank
producer, using only the parsed unary source dimension. -/
def setupThresholdTableScalars : Com :=
  .seq (.assign "raw.gate.i" (c 0))
    (.seq (.assign "unary.input.count" (v "source.M"))
      (.seq (.assign "unary.row.count"
          (.add (v "source.M") (c 1)))
        (.seq (.assign "unary.threshold.count"
            (v "unary.row.count"))
          (.seq (.assign "unary.M" (v "source.M"))
            (.assign "unary.rowStride"
              (.mul (c 2) (v "unary.row.count")))))))

theorem setupThresholdTableScalars_spec
    (B M : ℕ) (hB : 2 < B)
    (hM : M < B)
    (hCount : M + 1 < B)
    (hStride : 2 * (M + 1) < B) :
    Spec B
      (fun σ => σ.vars "source.M" = M)
      setupThresholdTableScalars
      (fun _ τ =>
        τ.vars "unary.input.count" = M ∧
        τ.vars "unary.row.count" = M + 1 ∧
        τ.vars "unary.threshold.count" = M + 1 ∧
        τ.vars "unary.M" = M ∧
        τ.vars "unary.rowStride" =
          2 * (M + 1) ∧
        τ.vars "raw.gate.i" = 0)
      16 := by
  intro σ hMσ
  dsimp [setupThresholdTableScalars, v, c, Expr.add, Expr.mul]
  run_vcg
  all_goals simp_all [v, c] <;> omega

/-- Reset the threshold producer's terminal gate cursor and switch
the row stride from `2(M+1)` to `M+1`. The intermediate last-row and
output-base arithmetic is carried by named machine registers. -/
def setupDecoderCopyScalars : Com :=
  .seq (.assign "raw.gate.i" (c 0))
    (.seq (.assign "unary.threshold.gate.limit"
        (v "unary.exactBase"))
      (.seq (.assign "unary.count.limit"
          (v "unary.row.count"))
        (.seq (.assign "unary.bit.limit"
            (v "unary.bitCount"))
          (.seq (.assign "unary.lastRowProduct"
              (.mul (v "unary.row.count")
                (v "unary.M")))
            (.seq (.assign "unary.lastRowTwice"
                (.mul (c 2)
                  (v "unary.lastRowProduct")))
              (.seq (.assign "unary.lastRowBase"
                  (.add (v "unary.M")
                    (v "unary.lastRowTwice")))
                (.seq (.assign "unary.exact.count"
                    (.mul (c 2)
                      (v "unary.row.count")))
                  (.seq (.assign "unary.outputBase"
                      (.add (v "unary.exactBase")
                        (v "unary.exact.count")))
                    (.seq (.assign "unary.rowStride"
                        (v "unary.row.count"))
                      (.assign "unary.coordinate.limit"
                        (v "source.N")))))))))))

theorem setupDecoderCopyScalars_spec
    (B N M : ℕ)
    (hB : 2 < B)
    (hN : N < B)
    (hM : M < B)
    (hCount : M + 1 < B)
    (hBits : Nat.size M < B)
    (hThreshold :
      unaryDecoderThresholdGates M < B)
    (hLastProduct : (M + 1) * M < B)
    (hLastTwice : 2 * ((M + 1) * M) < B)
    (hLastBase :
      M + 2 * ((M + 1) * M) < B)
    (hExact : unaryDecoderExactGates M < B)
    (hOutputBase : outputBase M < B)
    (hDecoder : unaryDecoderGates M < B) :
    Spec B
      (fun σ =>
        σ.vars "source.N" = N ∧
        σ.vars "source.M" = M ∧
        σ.vars "unary.M" = M ∧
        σ.vars "unary.row.count" = M + 1 ∧
        σ.vars "unary.bitCount" = Nat.size M ∧
        σ.vars "unary.exactBase" =
          unaryDecoderThresholdGates M ∧
        σ.vars "unary.decoderGateCount" =
          unaryDecoderGates M)
      setupDecoderCopyScalars
      (fun _ τ =>
        τ.vars "raw.gate.i" = 0 ∧
        τ.vars "unary.threshold.gate.limit" =
          unaryDecoderThresholdGates M ∧
        τ.vars "unary.count.limit" = M + 1 ∧
        τ.vars "unary.bit.limit" = Nat.size M ∧
        τ.vars "unary.M" = M ∧
        τ.vars "unary.lastRowBase" =
          M + 2 * ((M + 1) * M) ∧
        τ.vars "unary.exactBase" =
          unaryDecoderThresholdGates M ∧
        τ.vars "unary.outputBase" = outputBase M ∧
        τ.vars "unary.rowStride" = M + 1 ∧
        τ.vars "unary.coordinate.limit" = N ∧
        τ.vars "unary.bitCount" = Nat.size M ∧
        τ.vars "unary.decoderGateCount" =
          unaryDecoderGates M)
      32 := by
  intro σ ⟨hNσ, hMσ, hUnaryMσ,
    hRowσ, hBitsσ, hBaseσ, hDecoderσ⟩
  dsimp [setupDecoderCopyScalars, v, c, Expr.add, Expr.mul]
  run_vcg
  all_goals
    simp_all [v, c, outputBase,
      unaryDecoderExactGates,
      Nat.mul_assoc, Nat.mul_left_comm,
      Nat.mul_comm] <;> omega

/-- A single fixed physical command produces the short threshold
bank, resets its cursor and stride, and then fills the long decoder
bank and coordinate-output lookup array. -/
def produceUnaryDecoderPhysical : Com :=
  .seq setupThresholdTableScalars
    (.seq emitThresholdSeparateBank
      (.seq setupDecoderCopyScalars
        produceDecoderFromThresholdBank))

/-- Arithmetic bounds required by the two existing counted table
certificates. They are word-margin conditions, not oracle premises. -/
structure DecoderTableBounds (N M B : ℕ) : Prop where
  wordSeven : 7 < B
  input : M < B
  count : M + 1 < B
  thresholdStride : 2 * (M + 1) < B
  threshold : unaryDecoderThresholdGates M < B
  thresholdRows : ∀ k : Fin (M + 1),
    (2 * (M + 1)) * k.val < B ∧
    thresholdCurrentRowBase M k.val < B ∧
    (2 * (M + 1)) * (k.val - 1) < B ∧
    thresholdPreviousRowBase M k.val < B
  thresholdCells : ∀ (k r : Fin (M + 1)),
    2 * r.val < B ∧
    thresholdPreviousRowBase M k.val +
      2 * r.val < B ∧
    thresholdPreviousRowBase M k.val +
      2 * r.val - 1 < B ∧
    thresholdPreviousRowBase M k.val +
      2 * r.val + 1 < B ∧
    thresholdCurrentRowBase M k.val +
      2 * r.val < B
  bit : Nat.size M < B
  lastProduct : (M + 1) * M < B
  lastTwice : 2 * ((M + 1) * M) < B
  lastBase : M + 2 * ((M + 1) * M) < B
  exact : unaryDecoderExactGates M < B
  outputBaseBound : outputBase M < B
  decoder : unaryDecoderGates M < B
  exactCells : ∀ count : Fin (M + 1),
    2 * count.val < B ∧
    M + 2 * ((M + 1) * M) +
      2 * count.val < B ∧
    M + 2 * ((M + 1) * M) +
      2 * count.val + 3 < B ∧
    unaryDecoderThresholdGates M +
      2 * count.val < B
  outputCells : ∀
    (bit : Fin (Nat.size M))
    (count : Fin (M + 1)),
    2 * count.val < B ∧
    unaryDecoderThresholdGates M +
      2 * count.val < B ∧
    unaryDecoderThresholdGates M +
      2 * count.val + 1 < B ∧
    (M + 1) * bit.val < B ∧
    outputBase M +
      (M + 1) * bit.val < B ∧
    outputBase M +
      (M + 1) * bit.val +
      (count.val - 1) < B
  coordinate : N < B
  mapLength : N * Nat.size M < B
  mapBase : unaryDecoderThresholdGates M +
    unaryDecoderExactGates M < B
  coordinateCells : ∀ coordinate : Fin N,
    Nat.size M * coordinate.val < B ∧
    unaryDecoderGates M * coordinate.val < B ∧
    unaryDecoderGates M * coordinate.val +
      unaryDecoderThresholdGates M +
      unaryDecoderExactGates M < B
  mapCells : ∀
    (coordinate : Fin N)
    (bit : Fin (Nat.size M)),
    (M + 1) * bit.val < B ∧
    unaryDecoderGates M * coordinate.val +
      unaryDecoderThresholdGates M +
      unaryDecoderExactGates M +
      (M + 1) * bit.val < B ∧
    decoderOutputAddress M coordinate.val
      bit.val < B

/-- The machine costs are the exact costs of the already source-written
counted threshold and decoder passes. -/
def thresholdPassCost (M : ℕ) : ℕ :=
  ((15 + 8 + 4) * M + 6) +
    ((14 +
        ((2 + (4 + 40 + 30 + 9) + 4 + 2 +
            (4 + 40 + 30 + 9) + 4 + 4 + 4) *
          (M + 1) + 6) + 4 + 4) *
      (M + 1) + 6)

def decoderPassCost (N M : ℕ) : ℕ :=
  (((26 + 4) * unaryDecoderThresholdGates M + 6) +
    ((334 + 4) * (M + 1) + 6) +
    ((((87 + 4) * (M + 1) + 6 +
      4 + 4) * Nat.size M) + 6) +
    ((((25 + 4) * Nat.size M + 6 +
      4 + 4) * N) + 6))

def physicalDecoderCost (N M : ℕ) : ℕ :=
  16 + thresholdPassCost M + 32 + decoderPassCost N M

/-- The initial full decoder bank remains an empty correct prefix
through the scalar setup and the short threshold-table pass. -/
private theorem decoderPrefix_frame
    {B inputs outputs gates : ℕ}
    {σ τ : Env} {cost : ℕ}
    {command : Com}
    (Q : FairDivision.FE.BoolCircuit inputs outputs gates)
    (hRun : Run B command σ τ cost)
    (hk : "decoder.kind" ∉ command.warrs)
    (ha0 : "decoder.arg0" ∉ command.warrs)
    (ha1 : "decoder.arg1" ∉ command.warrs)
    (hPrefix : DecoderBoolGatePrefixes Q 0 σ) :
    DecoderBoolGatePrefixes Q 0 τ := by
  rcases hPrefix with ⟨hKind, hArg0, hArg1⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hRun.frame_arr "decoder.kind" hk]
    exact hKind
  · rw [hRun.frame_arr "decoder.arg0" ha0]
    exact hArg0
  · rw [hRun.frame_arr "decoder.arg1" ha1]
    exact hArg1

private theorem thresholdArrays_frame
    {B M : ℕ} {σ τ : Env} {cost : ℕ}
    {command : Com}
    (hRun : Run B command σ τ cost)
    (hk : "threshold.kind" ∉ command.warrs)
    (ha0 : "threshold.arg0" ∉ command.warrs)
    (ha1 : "threshold.arg1" ∉ command.warrs)
    (hArrays : ThresholdBoolGateArrays
      (unaryThresholdCircuit M) σ) :
    ThresholdBoolGateArrays
      (unaryThresholdCircuit M) τ := by
  apply (thresholdBoolGateArrays_iff
    (unaryThresholdCircuit M) τ).2
  obtain ⟨hKind, hArg0, hArg1⟩ :=
    (thresholdBoolGateArrays_iff
      (unaryThresholdCircuit M) σ).1 hArrays
  refine ⟨?_, ?_, ?_⟩
  · rw [hRun.frame_arr "threshold.kind" hk]
    exact hKind
  · rw [hRun.frame_arr "threshold.arg0" ha0]
    exact hArg0
  · rw [hRun.frame_arr "threshold.arg1" ha1]
    exact hArg1

private theorem thresholdPrefix_frame
    {B M : ℕ} {σ τ : Env} {cost : ℕ}
    {command : Com}
    (hRun : Run B command σ τ cost)
    (hk : "threshold.kind" ∉ command.warrs)
    (ha0 : "threshold.arg0" ∉ command.warrs)
    (ha1 : "threshold.arg1" ∉ command.warrs)
    (hPrefix : ThresholdBoolGatePrefixes
      (unaryThresholdCircuit M) 0 σ) :
    ThresholdBoolGatePrefixes
      (unaryThresholdCircuit M) 0 τ := by
  obtain ⟨hKind, hArg0, hArg1⟩ :=
    (thresholdBoolGatePrefixes_iff
      (unaryThresholdCircuit M) 0 σ).1 hPrefix
  apply (thresholdBoolGatePrefixes_iff
    (unaryThresholdCircuit M) 0 τ).2
  refine ⟨?_, ?_, ?_⟩
  · rw [hRun.frame_arr "threshold.kind" hk]
    exact hKind
  · rw [hRun.frame_arr "threshold.arg0" ha0]
    exact hArg0
  · rw [hRun.frame_arr "threshold.arg1" ha1]
    exact hArg1

/-- Exact physical threshold-to-decoder execution. The three
array banks begin at their proper capacities; the proof runs the
existing threshold and decoder table certificates in sequence and
establishes the final physical decoder arrays and output map. -/
theorem produceUnaryDecoderPhysical_spec
    (B N M : ℕ) (hM : 2 ≤ M)
    (h : DecoderTableBounds N M B) :
    let T := unaryThresholdCircuit M
    let Q := unaryDecoderCircuit M hM
    Spec B
      (fun σ =>
        σ.vars "source.N" = N ∧
        σ.vars "source.M" = M ∧
        σ.vars "unary.bitCount" = Nat.size M ∧
        σ.vars "unary.exactBase" =
          unaryDecoderThresholdGates M ∧
        σ.vars "unary.decoderGateCount" =
          unaryDecoderGates M ∧
        ThresholdBoolGatePrefixes T 0 σ ∧
        DecoderBoolGatePrefixes Q 0 σ ∧
        (σ.arrs "unary.decoderOutput").length =
          N * Nat.size M)
      produceUnaryDecoderPhysical
      (fun σ τ =>
        ThresholdBoolGateArrays T τ ∧
        DecoderBoolGateArrays Q τ ∧
        τ.arrs "unary.decoderOutput" =
          decoderOutputWords N M ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (physicalDecoderCost N M) := by
  dsimp
  intro σ ⟨hNσ, hMσ, hBitsσ,
    hBaseσ, hDecoderσ, hThresholdEmptyσ,
    hDecoderEmptyσ, hMapLengthσ⟩
  let T := unaryThresholdCircuit M
  let Q := unaryDecoderCircuit M hM
  obtain ⟨υ, rSetup, hInputυ,
    hRowυ, hCountυ, hUnaryMυ,
    hStrideυ, hCursorυ⟩ :=
    (setupThresholdTableScalars_spec
      B M ((show 2 < 7 by decide).trans h.wordSeven) h.input h.count
      h.thresholdStride) σ hMσ
  have hNυ : υ.vars "source.N" = N := by
    rw [rSetup.frame_var "source.N" (by decide)]
    exact hNσ
  have hBitsυ : υ.vars "unary.bitCount" =
      Nat.size M := by
    rw [rSetup.frame_var "unary.bitCount"
      (by decide)]
    exact hBitsσ
  have hBaseυ : υ.vars "unary.exactBase" =
      unaryDecoderThresholdGates M := by
    rw [rSetup.frame_var "unary.exactBase"
      (by decide)]
    exact hBaseσ
  have hDecoderυ :
      υ.vars "unary.decoderGateCount" =
        unaryDecoderGates M := by
    rw [rSetup.frame_var
      "unary.decoderGateCount" (by decide)]
    exact hDecoderσ
  have hThresholdEmptyυ :
      ThresholdBoolGatePrefixes T 0 υ := by
    exact thresholdPrefix_frame rSetup
      (by decide) (by decide) (by decide)
      hThresholdEmptyσ
  have hDecoderEmptyυ :
      DecoderBoolGatePrefixes Q 0 υ := by
    exact decoderPrefix_frame Q rSetup
      (by decide) (by decide) (by decide)
      hDecoderEmptyσ
  have hMapLengthυ :
      (υ.arrs "unary.decoderOutput").length =
        N * Nat.size M := by
    rw [rSetup.frame_arr "unary.decoderOutput"
      (by decide)]
    exact hMapLengthσ
  obtain ⟨θ, rThreshold, hThresholdArraysθ,
    _, hinThreshold, houtThreshold⟩ :=
    (emitThresholdSeparateBank_certificate
      M B h.wordSeven h.input h.count
      h.thresholdStride h.threshold
      h.thresholdRows h.thresholdCells)
      υ (by
        change ThresholdBoolGatePrefixes T 0 υ ∧
          υ.vars "unary.input.count" = M ∧
          υ.vars "unary.row.count" = M + 1 ∧
          υ.vars "unary.threshold.count" =
            M + 1 ∧
          υ.vars "unary.M" = M ∧
          υ.vars "unary.rowStride" =
            2 * (M + 1) ∧
          υ.vars "raw.gate.i" = 0
        exact ⟨hThresholdEmptyυ,
          hInputυ, hRowυ, hCountυ,
          hUnaryMυ, hStrideυ, hCursorυ⟩)
  have hThresholdθ : ThresholdBoolGateArrays T θ :=
    hThresholdArraysθ
  have hNθ : θ.vars "source.N" = N := by
    rw [rThreshold.frame_var "source.N"
      (by decide)]
    exact hNυ
  have hMθ : θ.vars "source.M" = M := by
    rw [rThreshold.frame_var "source.M"
      (by decide)]
    rw [rSetup.frame_var "source.M" (by decide)]
    exact hMσ
  have hUnaryMθ : θ.vars "unary.M" = M := by
    rw [rThreshold.frame_var "unary.M"
      (by decide)]
    exact hUnaryMυ
  have hRowθ : θ.vars "unary.row.count" =
      M + 1 := by
    rw [rThreshold.frame_var "unary.row.count"
      (by decide)]
    exact hRowυ
  have hBitsθ : θ.vars "unary.bitCount" =
      Nat.size M := by
    rw [rThreshold.frame_var "unary.bitCount"
      (by decide)]
    exact hBitsυ
  have hBaseθ : θ.vars "unary.exactBase" =
      unaryDecoderThresholdGates M := by
    rw [rThreshold.frame_var "unary.exactBase"
      (by decide)]
    exact hBaseυ
  have hDecoderθ :
      θ.vars "unary.decoderGateCount" =
        unaryDecoderGates M := by
    rw [rThreshold.frame_var
      "unary.decoderGateCount" (by decide)]
    exact hDecoderυ
  have hDecoderEmptyθ :
      DecoderBoolGatePrefixes Q 0 θ := by
    exact decoderPrefix_frame Q rThreshold
      (by decide) (by decide) (by decide)
      hDecoderEmptyυ
  have hMapLengthθ :
      (θ.arrs "unary.decoderOutput").length =
        N * Nat.size M := by
    rw [rThreshold.frame_arr
      "unary.decoderOutput" (by decide)]
    exact hMapLengthυ
  obtain ⟨ρ, rReset, hCursorρ,
    hThresholdLimitρ, hCountLimitρ,
    hBitLimitρ, hUnaryMρ, hLastBaseρ,
    hExactBaseρ, hOutputBaseρ,
    hStrideρ, hCoordinateρ,
    hBitsρ, hDecoderρ⟩ :=
    (setupDecoderCopyScalars_spec
      B N M ((show 2 < 7 by decide).trans h.wordSeven) h.coordinate h.input
      h.count h.bit h.threshold
      h.lastProduct h.lastTwice h.lastBase
      h.exact h.outputBaseBound h.decoder)
      θ ⟨hNθ, hMθ, hUnaryMθ,
        hRowθ, hBitsθ, hBaseθ, hDecoderθ⟩
  have hThresholdρ : ThresholdBoolGateArrays T ρ :=
    thresholdArrays_frame rReset
      (by decide) (by decide) (by decide)
      hThresholdθ
  have hDecoderEmptyρ :
      DecoderBoolGatePrefixes Q 0 ρ :=
    decoderPrefix_frame Q rReset
      (by decide) (by decide) (by decide)
      hDecoderEmptyθ
  have hMapLengthρ :
      (ρ.arrs "unary.decoderOutput").length =
        N * Nat.size M := by
    rw [rReset.frame_arr
      "unary.decoderOutput" (by decide)]
    exact hMapLengthθ
  obtain ⟨τ, rDecoder, hDecoderArraysτ,
    hOutputτ, hinDecoder, houtDecoder⟩ :=
    (produceDecoderFromThresholdBank_certificate
      N M B hM h.wordSeven h.input h.count
      h.bit h.threshold h.lastBase h.outputBaseBound
      h.decoder h.exactCells h.outputCells
      h.coordinate h.mapLength h.mapBase
      h.count h.coordinateCells h.mapCells)
      ρ (by
        change ThresholdBoolGateArrays T ρ ∧
          DecoderBoolGatePrefixes Q 0
            (renameEnv thresholdBankSwap.symm ρ) ∧
          ρ.vars "raw.gate.i" = 0 ∧
          ρ.vars "unary.threshold.gate.limit" =
            unaryDecoderThresholdGates M ∧
          ρ.vars "unary.count.limit" = M + 1 ∧
          ρ.vars "unary.bit.limit" = Nat.size M ∧
          ρ.vars "unary.M" = M ∧
          ρ.vars "unary.lastRowBase" =
            M + 2 * ((M + 1) * M) ∧
          ρ.vars "unary.exactBase" =
            unaryDecoderThresholdGates M ∧
          ρ.vars "unary.outputBase" = outputBase M ∧
          ρ.vars "unary.rowStride" = M + 1 ∧
          ρ.vars "unary.coordinate.limit" = N ∧
          ρ.vars "unary.bitCount" = Nat.size M ∧
          ρ.vars "unary.decoderGateCount" =
            unaryDecoderGates M ∧
          (ρ.arrs "unary.decoderOutput").length =
            N * Nat.size M
        refine ⟨hThresholdρ,
          (decoderBoolGatePrefixes_rename_iff
            Q 0 ρ).2 hDecoderEmptyρ,
          hCursorρ, hThresholdLimitρ,
          hCountLimitρ, hBitLimitρ,
          hUnaryMρ, hLastBaseρ,
          hExactBaseρ, hOutputBaseρ,
          hStrideρ, hCoordinateρ,
          hBitsρ, hDecoderρ, hMapLengthρ⟩)
  have hDecoderPhysicalτ :
      DecoderBoolGateArrays Q τ :=
    (decoderBoolGateArrays_rename_iff Q τ).1
      hDecoderArraysτ
  have hThresholdτ : ThresholdBoolGateArrays T τ :=
    thresholdArrays_frame rDecoder
      (by decide) (by decide) (by decide)
      hThresholdρ
  have hOutputPhysicalτ :
      τ.arrs "unary.decoderOutput" =
        decoderOutputWords N M := by
    simpa [renameEnv,
      thresholdBankSwap_outputMap] using hOutputτ
  refine ⟨τ, ?_,
    hThresholdτ, hDecoderPhysicalτ,
    hOutputPhysicalτ, ?_, ?_⟩
  · change Run B produceUnaryDecoderPhysical σ τ
      (16 + thresholdPassCost M + 32 + decoderPassCost N M)
    rw [Nat.add_assoc (16 + thresholdPassCost M) 32 (decoderPassCost N M),
      Nat.add_assoc 16 (thresholdPassCost M) (32 + decoderPassCost N M)]
    exact rSetup.seq (rThreshold.seq (rReset.seq rDecoder))
  · calc
      τ.inp = ρ.inp := hinDecoder
      _ = θ.inp := rReset.frame_inp (by decide)
      _ = υ.inp := hinThreshold
      _ = σ.inp := rSetup.frame_inp (by decide)
  · calc
      τ.out = ρ.out := houtDecoder
      _ = θ.out := rReset.out_eq (by decide)
      _ = υ.out := houtThreshold
      _ = σ.out := rSetup.out_eq (by decide)

end StrongSpernerThresholdDecoderScalarHandoffRAM
end FairDivision.FE.Hardness
