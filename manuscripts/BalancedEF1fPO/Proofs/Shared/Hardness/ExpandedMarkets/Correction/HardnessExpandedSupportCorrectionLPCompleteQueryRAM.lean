import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryCorrectionBudgetRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedSupportCorrectionLPQueryFromDataRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryAllowedTableRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryOnesRAM
import ArithmeticPrograms.RAM.RAMArrayLengthPreservation
import Lax109476Proofs.RamFrame
import Lax109476Proofs.RamEllipsoidUpdate
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Correction-LP request from the actual completed allocation

The fixed program reconstructs the source support table, loads the
completed allocation into the shared arithmetic workspace, computes its
row-surplus distance budget, and writes the precise correction request.
Only source arrays and fresh storage capacities are assumed initially.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SupportCorrectionCompleteQueryRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RamMatrixRows
open Lax109476Proofs.RamFrame
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.FE.RAMArrayLengthPreservation

def vectorArrays : List String :=
  ["fe.recovery.ones.s", "fe.recovery.ones.n", "fe.recovery.ones.d",
    "ell.normal.s", "ell.normal.n", "ell.normal.d",
    "ell.u.s", "ell.u.n", "ell.u.d",
    "fe.column.surplus.s", "fe.column.surplus.n", "fe.column.surplus.d"]

def matrixArrays : List String :=
  ["ell.shape.s", "ell.shape.n", "ell.shape.d"]

def singletonArrays : List String :=
  ["fe.correction.budget.array.s", "fe.correction.budget.array.n",
    "fe.correction.budget.array.d"]

def bankArrays : List String :=
  ["fe.pareto.bank.s", "fe.pareto.bank.n", "fe.pareto.bank.d"]

def queryArrays : List String :=
  ["fe.correction.lp.s", "fe.correction.lp.n", "fe.correction.lp.d"]

/-- Allocate this stage's workspace and retain every other source extent. -/
def extentWith (n : ℕ) (extra : String → ℕ) (name : String) : ℕ :=
  if name ∈ vectorArrays then n
  else if name ∈ matrixArrays then n * n
  else if name ∈ singletonArrays then 1
  else if name ∈ bankArrays then n * n + 1
  else if name ∈ queryArrays then SupportCorrectionLP.entryCount n
  else if name = "fe.allowed" then n * n
  else extra name

/-- Capacities of the correction writer's fixed physical workspaces. -/
def Workspace (n : ℕ) (σ : Env) : Prop :=
  (∀ a ∈ vectorArrays, (σ.arrs a).length = n) ∧
  (∀ a ∈ matrixArrays, (σ.arrs a).length = n * n) ∧
  (∀ a ∈ singletonArrays, (σ.arrs a).length = 1) ∧
  (∀ a ∈ bankArrays, (σ.arrs a).length = n * n + 1) ∧
  (∀ a ∈ queryArrays, (σ.arrs a).length = SupportCorrectionLP.entryCount n) ∧
  (σ.arrs "fe.allowed").length = n * n

theorem workspace_of_run {n B K : ℕ} {c : Com} {σ τ : Env}
    (h : Run B c σ τ K) (hσ : Workspace n σ) : Workspace n τ := by
  simpa only [Workspace, run_array_length h] using hσ

/-- The isolated workspace is initialized from capacities alone. -/
theorem workspace_init (n : ℕ) (extra : String → ℕ) (input : List ℕ) :
    Workspace n (initEnv (extentWith n extra) input) := by
  simp [Workspace, initEnv, extentWith, vectorArrays, matrixArrays,
    singletonArrays, bankArrays, queryArrays]

/-- Prepare the concrete matrix and the actual one-cell correction budget. -/
def prepareCorrectionDataRAM : Com :=
  .seq (.assign "vec.n" (.var "fe.n"))
    (.seq RecoveryOnesRAM.initializeOnes
      (.seq RecoveryMatrixVectorRAM.loadRecoveryMatrix
        RecoveryCorrectionBudgetRAM.correctionBudgetArrayRAM))

def prepareCorrectionDataCost (n H : ℕ) : ℕ :=
  2 + (33 * n + 18) + (2 + (71 * (n * n) + 24) + 2) +
    RecoveryCorrectionBudgetRAM.correctionBudgetArrayCost n H

/-- No mass sum or distance bound is supplied as an arithmetic answer. -/
theorem prepareCorrectionDataRAM_spec {n H : ℕ}
    (Y : Fin n → Fin n → ℚ) (B : ℕ) (hH : 1 ≤ H)
    (hY : ∀ i g, Height (Y i g) H)
    (hHB : H < B)
    (hWidth : RecoveryCorrectionBudgetRAM.WordBounds n H B) :
    Spec B
      (fun σ => Represents "fe.recovery.Y" (RationalMatrixRows.flat Y) σ ∧
        Workspace n σ ∧ σ.vars "fe.n" = n ∧ σ.vars "fe.n2" = n * n)
      prepareCorrectionDataRAM
      (fun _ τ => Represents "fe.recovery.Y" (RationalMatrixRows.flat Y) τ ∧
        Represents "fe.correction.budget.array"
          [SupportCorrectionLP.correctionBudget Y] τ ∧
        τ.vars "fe.n" = n)
      (prepareCorrectionDataCost n H) := by
  have hB : 1 < B := by have := hWidth.factor; omega
  have hDim : n * n + n + 1 < B := by
    have := hWidth.surplus.dimensions
    omega
  have hnB : n < B := by omega
  intro σ ⟨hYσ, hWorkspaceσ, hnσ, hn2σ⟩
  let ready := σ.setVar "vec.n" n
  have hCountEval : (Expr.var "fe.n").evalB B σ = some n :=
    evalB_var_iff.mpr ⟨hnσ.symm, hnσ ▸ hnB⟩
  have hCountRun : Run B (.assign "vec.n" (.var "fe.n")) σ ready 2 := Run.assign hCountEval
  have hWorkspaceReady := workspace_of_run hCountRun hWorkspaceσ
  obtain ⟨υ, hOnes, hOnesυ, _⟩ := (RecoveryOnesRAM.initializeOnes_spec n B hB hnB) ready
    ⟨hWorkspaceReady.1 _ (by simp [vectorArrays]),
      hWorkspaceReady.1 _ (by simp [vectorArrays]),
      hWorkspaceReady.1 _ (by simp [vectorArrays]), by simp [ready]⟩
  have hPrefix := hCountRun.seq hOnes
  have hWorkspaceυ := workspace_of_run hPrefix hWorkspaceσ
  have hnυ : υ.vars "fe.n" = n := (hPrefix.frame_var "fe.n" (by decide)).trans hnσ
  have hn2υ : υ.vars "fe.n2" = n * n := (hPrefix.frame_var "fe.n2" (by decide)).trans hn2σ
  have hYυ := Lax109476Proofs.RamEllipsoidUpdate.represents_frame hPrefix
    "fe.recovery.Y" _ hYσ (by decide) (by decide) (by decide)
  obtain ⟨θ, hLoad, hMatrixθ, _, hVecθ⟩ :=
    (RecoveryMatrixVectorRAM.loadRecoveryMatrix_spec (H := H) Y B hB hDim hHB hY) υ
      ⟨hYυ, hWorkspaceυ.2.1 _ (by simp [matrixArrays]), hWorkspaceυ.2.1 _ (by simp [matrixArrays]),
        hWorkspaceυ.2.1 _ (by simp [matrixArrays]), hnυ, hn2υ⟩
  have hWorkspaceθ := workspace_of_run hLoad hWorkspaceυ
  have hVectors := hWorkspaceθ.1
  have hSingletons := hWorkspaceθ.2.2.1
  have hOnesθ := Lax109476Proofs.RamEllipsoidUpdate.represents_frame hLoad
    "fe.recovery.ones" _ hOnesυ (by decide) (by decide) (by decide)
  have hnθ : θ.vars "fe.n" = n := (hLoad.frame_var "fe.n" (by decide)).trans hnυ
  obtain ⟨τ, hBudget, hBudgetArray, _, hnτ⟩ :=
    (RecoveryCorrectionBudgetRAM.correctionBudgetArrayRAM_spec Y B hH hY hWidth) θ
      ⟨hMatrixθ, hOnesθ,
        hVectors _ (by simp [vectorArrays]), hVectors _ (by simp [vectorArrays]),
        hVectors _ (by simp [vectorArrays]), hVectors _ (by simp [vectorArrays]),
        hVectors _ (by simp [vectorArrays]), hVectors _ (by simp [vectorArrays]),
        hVectors _ (by simp [vectorArrays]), hVectors _ (by simp [vectorArrays]),
        hVectors _ (by simp [vectorArrays]), hSingletons _ (by simp [singletonArrays]),
        hSingletons _ (by simp [singletonArrays]), hSingletons _ (by simp [singletonArrays]),
        hVecθ, hnθ⟩
  have hRun : Run B prepareCorrectionDataRAM σ τ (prepareCorrectionDataCost n H) := by
    simpa only [prepareCorrectionDataRAM, prepareCorrectionDataCost, Nat.add_assoc] using
      hCountRun.seq (hOnes.seq (hLoad.seq hBudget))
  have hYτ := Lax109476Proofs.RamEllipsoidUpdate.represents_frame hRun
    "fe.recovery.Y" _ hYσ (by decide) (by decide) (by decide)
  exact ⟨τ, hRun, hYτ, hBudgetArray, hnτ⟩

/-- One fixed program handles all source dimensions. -/
def completeCorrectionQueryRAM : Com :=
  .seq (.assign "fe.n2" (.mul (.var "fe.n") (.var "fe.n")))
    (.seq RecoveryAllowedTableRAM.buildAllowedTable
      (.seq prepareCorrectionDataRAM
        SupportCorrectionLP.correctionLPQueryFromDataRAM))

def completeCorrectionQueryCost (n H : ℕ) : ℕ :=
  4 + ((47 + 4) * (n * n) + 6) + prepareCorrectionDataCost n H +
    SupportCorrectionLP.correctionLPQueryFromDataCost n

/-- The request is exactly the support-correction LP with its calculated
`2n` row-surplus budget, and not an arbitrary supplied rational budget. -/
theorem completeCorrectionQueryRAM_spec {n H : ℕ}
    (hn : 0 < n)
    (u Y : Fin n → Fin n → ℚ) (q : Fin n → ℚ)
    (hu0 : ∀ i g, 0 ≤ u i g)
    (B : ℕ) (hH : 1 ≤ H)
    (hu : ∀ i g, Height (u i g) H)
    (hY : ∀ i g, Height (Y i g) H)
    (hq : ∀ g, Height (q g) H)
    (hBudgetWidth : RecoveryCorrectionBudgetRAM.WordBounds n H B)
    (hClassifier : SupportCorrectionLP.CorrectionClassifierWidth n B)
    (hHeight : SupportCorrectionLP.queryHeight H
      (RecoveryCorrectionBudgetRAM.operandHeight n H *
        RecoveryCorrectionBudgetRAM.operandHeight n H) < B)
    (hCount : SupportCorrectionLP.entryCount n < B) :
    Spec B
      (fun σ => Represents "fe.source.u" (RationalMatrixRows.flat u) σ ∧
        Represents "fe.recovery.Y" (RationalMatrixRows.flat Y) σ ∧
        Represents "fe.recovery.q" (List.ofFn q) σ ∧
        Workspace n σ ∧ σ.vars "fe.n" = n)
      completeCorrectionQueryRAM
      (fun σ τ => τ.out = σ.out ++
        Lax109476.RationalEncoding.encodeProgram
          (SupportCorrectionLP.program (sourceAllowedBool u q) Y
            (SupportCorrectionLP.correctionBudget Y)))
      (completeCorrectionQueryCost n H) := by
  have hB : 1 < B := by have := hBudgetWidth.factor; nlinarith
  have hDim : n * n + n + 1 < B := by
    have := hBudgetWidth.surplus.dimensions
    omega
  have hHB : H < B := by
    dsimp [SupportCorrectionLP.queryHeight] at hHeight
    omega
  intro σ ⟨hUσ, hYσ, hqσ, hWorkspaceσ, hnσ⟩
  let υ := σ.setVar "fe.n2" (n * n)
  have hSetSquare : Run B
      (.assign "fe.n2" (.mul (.var "fe.n") (.var "fe.n"))) σ υ 4 := by
    have hnB : n < B := by omega
    have hnnB : n * n < B := by omega
    have hnEval : (Expr.var "fe.n").evalB B σ = some n :=
      evalB_var_iff.mpr ⟨hnσ.symm, hnσ ▸ hnB⟩
    exact Run.assign (evalB_bin (op := .mul) hnEval hnEval hnnB)
  have hWorkspaceυ := workspace_of_run hSetSquare hWorkspaceσ
  have hContextυ : RecoveryAllowedTableRAM.Context u q υ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [υ, Represents] using hUσ
    · simpa [υ, Represents] using hqσ
    · simpa [υ] using hnσ
    · simp [υ]
  obtain ⟨θ, hAllowed, hAllowedθ, hContextθ⟩ :=
    (RecoveryAllowedTableRAM.buildAllowedTable_spec hn u q hu0 B
      hB hDim hHB hHB hu hq)
      υ ⟨hContextυ, hWorkspaceυ.2.2.2.2.2⟩
  have hPrepareAllowed := hSetSquare.seq hAllowed
  have hYθ := Lax109476Proofs.RamEllipsoidUpdate.represents_frame hPrepareAllowed
    "fe.recovery.Y" _ hYσ (by decide) (by decide) (by decide)
  have hWorkspaceθ := workspace_of_run hPrepareAllowed hWorkspaceσ
  obtain ⟨ξ, hData, hYξ, hBudgetξ, hnξ⟩ :=
    (prepareCorrectionDataRAM_spec Y B hH hY hHB hBudgetWidth)
      θ ⟨hYθ, hWorkspaceθ, hContextθ.2.2.1, hContextθ.2.2.2⟩
  have hWorkspaceξ := workspace_of_run hData hWorkspaceθ
  have hAllowedξ : ξ.arrs "fe.allowed" =
      SupportCorrectionLP.allowedWordArray (sourceAllowedBool u q) :=
    (hData.frame_arr "fe.allowed" (by decide)).trans hAllowedθ
  obtain ⟨τ, hQuery, hOut⟩ :=
    (SupportCorrectionLP.correctionLPQueryFromDataRAM_spec
      (sourceAllowedBool u q) Y (SupportCorrectionLP.correctionBudget Y) B
      hClassifier hHeight hCount hY
      (RecoveryCorrectionBudgetRAM.correctionBudget_height Y hH hY))
      ξ (by
        rcases hWorkspaceξ with ⟨hv, hm, hs, hb, hquery, ha⟩
        exact ⟨hYξ, hBudgetξ, hAllowedξ,
          hb _ (by simp [bankArrays]), hb _ (by simp [bankArrays]),
          hb _ (by simp [bankArrays]),
          hquery _ (by simp [queryArrays]), hquery _ (by simp [queryArrays]),
          hquery _ (by simp [queryArrays]), hnξ⟩)
  have hPreparation := hSetSquare.seq (hAllowed.seq hData)
  refine ⟨τ, ?_, ?_⟩
  · simpa [completeCorrectionQueryRAM, completeCorrectionQueryCost,
      Nat.add_assoc] using hSetSquare.seq (hAllowed.seq (hData.seq hQuery))
  · change τ.out = σ.out ++ Lax109476.RationalEncoding.encodeProgram _
    exact hOut.trans (congrArg (· ++ Lax109476.RationalEncoding.encodeProgram
      (SupportCorrectionLP.program (sourceAllowedBool u q) Y
        (SupportCorrectionLP.correctionBudget Y))) (hPreparation.out_eq (by decide)))

end SupportCorrectionCompleteQueryRAM
end FairDivision.FE.Hardness
