import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryColumnBudgetRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryPriceMaskRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryOnesRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLPExtraRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLPCapVectorRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryScalarArrayRAM
import Lax109476Proofs.RamFrame
import Lax109476Proofs.RamEllipsoidUpdate
import Lax109476Proofs.RamZeroArray
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Prepare every derived input of the column-completion LP

The physical retained allocation, prices, and scalar price cap are the
inputs.  This fixed program initializes the arithmetic workspaces,
computes the nonzero-price mask, selected deficit and total budget,
computes the common expenditure increment and every row cap, and
stores the budget as a canonical one-cell array.


-/

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

namespace FairDivision.FE.Hardness
namespace SourceColumnDerivedDataRAM

open RecoveryBudgetMatrixForm RecoveryBudgetHeight
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RamMatrixRows
open Lax109476Proofs.RamDotProduct
open Lax109476Proofs.RamFrame
open Lax109476Proofs.RationalArithmeticBounds

attribute [local simp] Expr.size

/-- One bound for the cap and the computed selected deficit. -/
def extraOperandHeight (n H : ℕ) : ℕ := max H (deficitHeight n H)

/-- One bound for matrix entries, prices, and their shared increment. -/
def capInputHeight (n H : ℕ) : ℕ := max H (H * deficitHeight n H)

structure WordBounds (n H B : ℕ) : Prop where
  budget : RecoveryColumnBudgetRAM.WordBounds n H B
  extra : 2 * (extraOperandHeight n H) ^ 2 + 3 < B
  caps : 2 * (cap n (capInputHeight n H)) ^ 2 + 3 < B

open FairDivision.FE.RAMArrayLengthPreservation (run_array_length)

local macro "keep_array" "[" run:term "," bank:term "," prior:term "]" : tactic => `(tactic|
  exact Lax109476Proofs.RamEllipsoidUpdate.represents_frame $run $bank _ $prior
    (by decide) (by decide) (by decide))

/-- All source data are computed by a fixed command independent of `n`. -/
def prepareColumnDerivedData : Com :=
  .seq (.assign "fe.n2" (.mul (.var "fe.n") (.var "fe.n")))
    (.seq (.assign "vec.n" (.var "fe.n"))
      (.seq RecoveryOnesRAM.initializeOnes
        (.seq (Lax109476Proofs.RamZeroArray.zeroRationalArray "fe.column.mask")
          (.seq (Lax109476Proofs.RamZeroArray.zeroRationalArray "fe.column.cap")
            (.seq RecoveryMatrixVectorRAM.loadRecoveryMatrix
              (.seq RecoveryPriceMaskRAM.maskLoop
                (.seq RecoveryColumnBudgetRAM.columnBudgetRAM
                  (.seq SourceColumnLP.columnExtraRAM
                    (.seq SourceColumnLP.capVectorLoop
                      (.seq (.assign "vec.n" (.lit 1))
                        (.seq (Lax109476Proofs.RamZeroArray.zeroRationalArray
                          "fe.column.budget.array")
                          (RecoveryScalarArrayRAM.storeSingleton
                            "fe.column.budget" "fe.column.budget.array"))))))))))))

def prepareColumnDerivedDataCost (n H : ℕ) : ℕ :=
  4 + 2 + (33 * n + 18) + (33 * n + 18) + (33 * n + 18) +
    (2 + (71 * (n * n) + 24) + 2) +
    ((49 + 4) * n + 6) + RecoveryColumnBudgetRAM.columnBudgetCost n H +
    (72 * (extraOperandHeight n H).size + 82) +
    ((SourceColumnLP.rowPriceCapCost n (capInputHeight n H) + 19 + 4) * n + 6) +
    2 + (33 * 1 + 18) + 21

/-- The complete cap vector and budget array are calculated from the
actual source data, with no arithmetic oracle or precomputed bank. -/
theorem prepareColumnDerivedData_spec {n H : ℕ}
    (Y : Fin n → Fin n → ℚ) (q : Fin n → ℚ) (M : ℚ) (B : ℕ)
    (hH : 1 ≤ H)
    (hY : ∀ i g, Height (Y i g) H)
    (hq : ∀ g, Height (q g) H) (hM : Height M H)
    (hWidth : WordBounds n H B) :
    Spec B
      (fun σ => Represents "fe.recovery.Y" (RationalMatrixRows.flat Y) σ ∧
        Represents "fe.recovery.q" (List.ofFn q) σ ∧
        Value "fe.column.M" M σ ∧
        (σ.arrs "fe.recovery.ones.s").length = n ∧
        (σ.arrs "fe.recovery.ones.n").length = n ∧
        (σ.arrs "fe.recovery.ones.d").length = n ∧
        (σ.arrs "fe.column.mask.s").length = n ∧
        (σ.arrs "fe.column.mask.n").length = n ∧
        (σ.arrs "fe.column.mask.d").length = n ∧
        (σ.arrs "fe.column.cap.s").length = n ∧
        (σ.arrs "fe.column.cap.n").length = n ∧
        (σ.arrs "fe.column.cap.d").length = n ∧
        (σ.arrs "ell.shape.s").length = n * n ∧
        (σ.arrs "ell.shape.n").length = n * n ∧
        (σ.arrs "ell.shape.d").length = n * n ∧
        (σ.arrs "ell.normal.s").length = n ∧
        (σ.arrs "ell.normal.n").length = n ∧
        (σ.arrs "ell.normal.d").length = n ∧
        (σ.arrs "ell.u.s").length = n ∧
        (σ.arrs "ell.u.n").length = n ∧
        (σ.arrs "ell.u.d").length = n ∧
        (σ.arrs "fe.column.surplus.s").length = n ∧
        (σ.arrs "fe.column.surplus.n").length = n ∧
        (σ.arrs "fe.column.surplus.d").length = n ∧
        (σ.arrs "fe.column.budget.array.s").length = 1 ∧
        (σ.arrs "fe.column.budget.array.n").length = 1 ∧
        (σ.arrs "fe.column.budget.array.d").length = 1 ∧
        σ.vars "fe.n" = n)
      prepareColumnDerivedData
      (fun _ τ => Represents "fe.column.cap"
          (List.ofFn (SourceColumnLP.rowPriceCap Y q M)) τ ∧
        Represents "fe.column.budget.array" [SourceColumnLP.surplusBudget Y q] τ ∧
        Represents "fe.recovery.Y" (RationalMatrixRows.flat Y) τ ∧
        Represents "fe.recovery.q" (List.ofFn q) τ ∧
        τ.vars "fe.n" = n ∧ τ.vars "fe.n2" = n * n)
      (prepareColumnDerivedDataCost n H) := by
  have hDim := hWidth.budget.deficit.dimensions
  have hLoadBound : n * n + n + 1 < B := by omega
  have hB : 1 < B := by have := hWidth.extra; omega
  have hnB : n < B := by omega
  have hn2B : n * n < B := by omega
  have hHB : H < B := by
    have hmax : H ≤ extraOperandHeight n H := Nat.le_max_left _ _
    have hSquare := Nat.le_self_pow (n := 2) (by decide) (extraOperandHeight n H)
    have hExtraWidth := hWidth.extra
    omega
  have hBudgetB : columnBudgetHeight n H < B := by
    have hFinish := hWidth.budget.finish
    rw [columnBudgetHeight, Nat.mul_assoc, ← pow_two]
    omega
  have hExtraHeight : Height (M * SourceColumnLP.selectedDeficit Y q)
      (H * deficitHeight n H) :=
    height_mul _ _ H (deficitHeight n H) hM
      (selectedDeficit_height Y q hH hY)
  have hCapH : 1 ≤ capInputHeight n H :=
    hH.trans (Nat.le_max_left _ _)
  have hYCap : ∀ i g, Height (Y i g) (capInputHeight n H) := by
    intro i g
    exact height_mono _ (hY i g) (Nat.le_max_left _ _)
  have hqCap : ∀ g, Height (q g) (capInputHeight n H) := by
    intro g
    exact height_mono _ (hq g) (Nat.le_max_left _ _)
  have hExtraCap := height_mono _ hExtraHeight
    (Nat.le_max_right H (H * deficitHeight n H))
  intro σ ⟨hYσ, hqσ, hMσ, hOneS, hOneN, hOneD, hMaskS, hMaskN, hMaskD,
    hCapS, hCapN, hCapD, hShapeS, hShapeN, hShapeD, hNormalS, hNormalN, hNormalD,
    hUS, hUN, hUD, hSurplusS, hSurplusN, hSurplusD, hBudgetS, hBudgetN, hBudgetD, hnσ⟩
  let σ₀ := σ.setVar "fe.n2" (n * n)
  have hEvalN : (Expr.var "fe.n").evalB B σ = some n := by
    simpa only [hnσ] using evalB_var (B := B) (σ := σ) (x := "fe.n") (hnσ ▸ hnB)
  have hSquareEval : (Expr.mul (.var "fe.n") (.var "fe.n")).evalB B σ =
      some (n * n) := by
    simpa only [Bop.apply_mul] using (evalB_bin (op := .mul) hEvalN hEvalN hn2B)
  have hSquare : Run B (.assign "fe.n2" (.mul (.var "fe.n") (.var "fe.n"))) σ σ₀ 4 :=
    Run.assign hSquareEval
  let σ₁ := σ₀.setVar "vec.n" n
  have hEvalN₀ : (Expr.var "fe.n").evalB B σ₀ = some n := by
    have hnσ₀ : σ₀.vars "fe.n" = n := by simpa [σ₀] using hnσ
    simpa only [hnσ₀] using evalB_var (B := B) (σ := σ₀) (x := "fe.n") (hnσ₀ ▸ hnB)
  have hVecN : Run B (.assign "vec.n" (.var "fe.n")) σ₀ σ₁ 2 := Run.assign hEvalN₀
  obtain ⟨υ, hOnesRun, hOnesυ, hCountυ⟩ := RecoveryOnesRAM.initializeOnes_spec n B hB hnB σ₁
    ⟨by simpa [σ₀, σ₁] using hOneS, by simpa [σ₀, σ₁] using hOneN,
      by simpa [σ₀, σ₁] using hOneD, by simp [σ₁]⟩
  have hBeforeMask := hSquare.seq (hVecN.seq hOnesRun)
  obtain ⟨θ, hZeroMaskRun, hZeroMaskθ, hCountθ, _⟩ :=
    Lax109476Proofs.RamZeroArray.zeroRationalArray_spec B n "fe.column.mask" hnB hB υ
      ⟨(run_array_length hBeforeMask "fe.column.mask.s").trans hMaskS,
        (run_array_length hBeforeMask "fe.column.mask.n").trans hMaskN,
        (run_array_length hBeforeMask "fe.column.mask.d").trans hMaskD,
        hCountυ⟩
  have hBeforeCaps := hBeforeMask.seq hZeroMaskRun
  obtain ⟨ξ, hZeroCapsRun, hZeroCapsξ, _, _⟩ :=
    Lax109476Proofs.RamZeroArray.zeroRationalArray_spec B n "fe.column.cap" hnB hB θ
      ⟨(run_array_length hBeforeCaps "fe.column.cap.s").trans hCapS,
        (run_array_length hBeforeCaps "fe.column.cap.n").trans hCapN,
        (run_array_length hBeforeCaps "fe.column.cap.d").trans hCapD,
        hCountθ⟩
  have hBeforeLoad := hBeforeCaps.seq hZeroCapsRun
  have hYξ : Represents "fe.recovery.Y" (RationalMatrixRows.flat Y) ξ := by
    keep_array [hBeforeLoad, "fe.recovery.Y", hYσ]
  have hnξ : ξ.vars "fe.n" = n := (hBeforeLoad.frame_var _ (by decide)).trans hnσ
  have hAfterSquare := hVecN.seq (hOnesRun.seq (hZeroMaskRun.seq hZeroCapsRun))
  have hn2ξ : ξ.vars "fe.n2" = n * n := by
    simpa [σ₀] using hAfterSquare.frame_var "fe.n2" (by decide)
  have hLoadSpec := RecoveryMatrixVectorRAM.loadRecoveryMatrix_spec
    (n := n) (H := H) Y B hB hLoadBound hHB hY
  obtain ⟨ρ, hLoadRun, hShapeρ, _, hCountρ⟩ :=
    hLoadSpec ξ
      ⟨hYξ, (run_array_length hBeforeLoad "ell.shape.s").trans hShapeS,
        (run_array_length hBeforeLoad "ell.shape.n").trans hShapeN,
        (run_array_length hBeforeLoad "ell.shape.d").trans hShapeD, hnξ, hn2ξ⟩
  have hBeforePriceMask := hBeforeLoad.seq hLoadRun
  have hqρ : Represents "fe.recovery.q" (List.ofFn q) ρ := by
    keep_array [hBeforePriceMask, "fe.recovery.q", hqσ]
  have hMaskρ : Represents "fe.column.mask" (List.replicate n 0) ρ := by
    keep_array [(hZeroCapsRun.seq hLoadRun), "fe.column.mask", hZeroMaskθ]
  have hnρ : ρ.vars "fe.n" = n := (hBeforePriceMask.frame_var _ (by decide)).trans hnσ
  obtain ⟨κ, hMaskRun, hComputedMask, _, _⟩ :=
    RecoveryPriceMaskRAM.maskLoop_spec q B H hB hnB hHB hq ρ ⟨hqρ, hMaskρ, hnρ⟩
  have hBeforeBudget := hBeforePriceMask.seq hMaskRun
  have hShapeκ : MatrixRows "ell.shape" Y κ := by
    intro i
    simpa only [Slice,
      hMaskRun.frame_arr ("ell.shape" ++ ".s") (by decide),
      hMaskRun.frame_arr ("ell.shape" ++ ".n") (by decide),
      hMaskRun.frame_arr ("ell.shape" ++ ".d") (by decide)] using hShapeρ i
  have hOnesκ : Represents "fe.recovery.ones" (List.ofFn (ones n)) κ := by
    keep_array [(hZeroMaskRun.seq (hZeroCapsRun.seq (hLoadRun.seq hMaskRun))), "fe.recovery.ones", hOnesυ]
  have hCountκ : κ.vars "vec.n" = n :=
    (hMaskRun.frame_var _ (by decide)).trans hCountρ
  have hnκ : κ.vars "fe.n" = n := (hBeforeBudget.frame_var _ (by decide)).trans hnσ
  obtain ⟨η, hBudgetRun, hBudgetValue, hDeficitValue, _, _, _, _⟩ :=
    RecoveryColumnBudgetRAM.columnBudgetRAM_spec Y q B hH hY hWidth.budget κ
      ⟨hShapeκ, hComputedMask, hOnesκ,
        (run_array_length hBeforeBudget "ell.normal.s").trans hNormalS,
        (run_array_length hBeforeBudget "ell.normal.n").trans hNormalN,
        (run_array_length hBeforeBudget "ell.normal.d").trans hNormalD,
        (run_array_length hBeforeBudget "ell.u.s").trans hUS,
        (run_array_length hBeforeBudget "ell.u.n").trans hUN,
        (run_array_length hBeforeBudget "ell.u.d").trans hUD,
        (run_array_length hBeforeBudget "fe.column.surplus.s").trans hSurplusS,
        (run_array_length hBeforeBudget "fe.column.surplus.n").trans hSurplusN,
        (run_array_length hBeforeBudget "fe.column.surplus.d").trans hSurplusD, hCountκ, hnκ⟩
  have hBeforeExtra := hBeforeBudget.seq hBudgetRun
  have hMη : Value "fe.column.M" M η := by
    simpa only [Value,
      hBeforeExtra.frame_var ("fe.column.M" ++ ".s") (by decide),
      hBeforeExtra.frame_var ("fe.column.M" ++ ".n") (by decide),
      hBeforeExtra.frame_var ("fe.column.M" ++ ".d") (by decide)] using hMσ
  obtain ⟨extraState, hExtraRun, hExtraValue, _, _⟩ :=
    SourceColumnLP.columnExtraRAM_spec M (SourceColumnLP.selectedDeficit Y q)
      B (extraOperandHeight n H) hWidth.extra
      (height_mono _ hM (Nat.le_max_left _ _))
      (height_mono _ (selectedDeficit_height Y q hH hY) (Nat.le_max_right _ _)) η
      ⟨hMη, hDeficitValue⟩
  have hBeforeCapsLoop := hBeforeExtra.seq hExtraRun
  have hYExtra : Represents "fe.recovery.Y" (RationalMatrixRows.flat Y) extraState := by
    keep_array [hBeforeCapsLoop, "fe.recovery.Y", hYσ]
  have hqExtra : Represents "fe.recovery.q" (List.ofFn q) extraState := by
    keep_array [hBeforeCapsLoop, "fe.recovery.q", hqσ]
  have hCapsExtra : Represents "fe.column.cap" (List.replicate n 0) extraState := by
    keep_array [(hLoadRun.seq (hMaskRun.seq (hBudgetRun.seq hExtraRun))), "fe.column.cap", hZeroCapsξ]
  have hnExtra : extraState.vars "fe.n" = n := (hBeforeCapsLoop.frame_var _ (by decide)).trans hnσ
  obtain ⟨μ, hCapsRun, hCapArray, _, _, _, _⟩ :=
    SourceColumnLP.capVectorLoop_spec Y q M B hCapH hYCap hqCap hExtraCap
      hLoadBound hWidth.caps extraState
      ⟨RationalMatrixRows.matrixRows_of_represents _ Y extraState hYExtra, hqExtra, hExtraValue, hCapsExtra, hnExtra⟩
  let μ₀ := μ.setVar "vec.n" 1
  have hSetOne : Run B (.assign "vec.n" (.lit 1)) μ μ₀ 2 := Run.assign (evalB_lit hB)
  have hBeforeZeroBudget := hBeforeCapsLoop.seq (hCapsRun.seq hSetOne)
  obtain ⟨ν, hZeroBudgetRun, hZeroBudgetArray, _, _⟩ :=
    Lax109476Proofs.RamZeroArray.zeroRationalArray_spec B 1 "fe.column.budget.array" hB hB μ₀
      ⟨(run_array_length hBeforeZeroBudget "fe.column.budget.array.s").trans hBudgetS,
        (run_array_length hBeforeZeroBudget "fe.column.budget.array.n").trans hBudgetN,
        (run_array_length hBeforeZeroBudget "fe.column.budget.array.d").trans hBudgetD,
        by simp [μ₀]⟩
  have hBudgetν : Value "fe.column.budget" (SourceColumnLP.surplusBudget Y q) ν := by
    have hKeep := hExtraRun.seq (hCapsRun.seq (hSetOne.seq hZeroBudgetRun))
    simpa only [Value,
      hKeep.frame_var ("fe.column.budget" ++ ".s") (by decide),
      hKeep.frame_var ("fe.column.budget" ++ ".n") (by decide),
      hKeep.frame_var ("fe.column.budget" ++ ".d") (by decide)] using hBudgetValue
  obtain ⟨τ, hStoreRun, hBudgetArray⟩ :=
    RecoveryScalarArrayRAM.storeSingleton_spec "fe.column.budget" "fe.column.budget.array"
      (SourceColumnLP.surplusBudget Y q) B (columnBudgetHeight n H)
      hB hBudgetB (columnBudget_height Y q hH hY)
      (by
        intro s hs t ht
        simp [Lax109476Proofs.RamCopy.suffixes] at hs ht
        rcases hs with rfl | rfl | rfl <;>
          rcases ht with rfl | rfl | rfl <;> decide)
      ν ⟨hBudgetν, hZeroBudgetArray⟩
  have hRest := hVecN.seq (hOnesRun.seq (hZeroMaskRun.seq (hZeroCapsRun.seq
    (hLoadRun.seq (hMaskRun.seq (hBudgetRun.seq (hExtraRun.seq
      (hCapsRun.seq (hSetOne.seq (hZeroBudgetRun.seq hStoreRun))))))))))
  have hRun : Run B prepareColumnDerivedData σ τ (prepareColumnDerivedDataCost n H) := by
    simpa only [prepareColumnDerivedData, prepareColumnDerivedDataCost, Nat.add_assoc] using
      hSquare.seq hRest
  refine ⟨τ, hRun, ?_, hBudgetArray, ?_, ?_, (hRun.frame_var _ (by decide)).trans hnσ, ?_⟩
  · keep_array [(hSetOne.seq (hZeroBudgetRun.seq hStoreRun)), "fe.column.cap", hCapArray]
  · keep_array [hRun, "fe.recovery.Y", hYσ]
  · keep_array [hRun, "fe.recovery.q", hqσ]
  · simpa [σ₀] using hRest.frame_var "fe.n2" (by decide)

end SourceColumnDerivedDataRAM
end FairDivision.FE.Hardness
