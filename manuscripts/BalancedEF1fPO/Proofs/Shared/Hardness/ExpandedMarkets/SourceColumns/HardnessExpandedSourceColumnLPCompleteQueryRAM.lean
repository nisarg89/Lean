import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLPDerivedDataRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLPQueryFromDataRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryAllowedTableRAM
import ArithmeticPrograms.RAM.RAMArrayLengthPreservation
import Lax808846Proofs.Frame
import Lax109476Proofs.RamEllipsoidUpdate
import Mathlib.Tactic

/-!
# Column-completion request from the actual retained source market

This fixed command starts with the retained matrix, normalized prices,
source utilities, and scalar cap. It computes the allowed-edge table,
every derived cap and budget, the coefficient bank, and the exact LP
request. In particular, its precondition contains neither the allowed
bits nor any derived arithmetic answer.

The workspace predicate lists only the capacities of fresh arrays.
It imposes no condition on their initial contents.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SourceColumnCompleteQueryRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.FE.RAMArrayLengthPreservation

def vectorArrays : List String :=
  ["fe.recovery.ones.s", "fe.recovery.ones.n", "fe.recovery.ones.d",
    "fe.column.mask.s", "fe.column.mask.n", "fe.column.mask.d",
    "fe.column.cap.s", "fe.column.cap.n", "fe.column.cap.d",
    "ell.normal.s", "ell.normal.n", "ell.normal.d",
    "ell.u.s", "ell.u.n", "ell.u.d",
    "fe.column.surplus.s", "fe.column.surplus.n", "fe.column.surplus.d"]

def matrixArrays : List String :=
  ["ell.shape.s", "ell.shape.n", "ell.shape.d"]

def singletonArrays : List String :=
  ["fe.column.budget.array.s", "fe.column.budget.array.n",
    "fe.column.budget.array.d"]

def bankArrays : List String :=
  ["fe.pareto.bank.s", "fe.pareto.bank.n", "fe.pareto.bank.d"]

def queryArrays : List String :=
  ["fe.column.lp.s", "fe.column.lp.n", "fe.column.lp.d"]

/-- Allocate this stage's workspace and retain every other source extent. -/
def extentWith (n : ℕ) (extra : String → ℕ) (name : String) : ℕ :=
  if name ∈ vectorArrays then n
  else if name ∈ matrixArrays then n * n
  else if name ∈ singletonArrays then 1
  else if name ∈ bankArrays then n * n + n + n + 1
  else if name ∈ queryArrays then SourceColumnLP.entryCount n
  else if name = "fe.allowed" then n * n
  else extra name

/-- Only storage sizes are prescribed; every workspace word may initially
be arbitrary. The source utility, allocation, and price arrays are separate. -/
def Workspace (n : ℕ) (σ : Env) : Prop :=
  (∀ a ∈ vectorArrays, (σ.arrs a).length = n) ∧
  (∀ a ∈ matrixArrays, (σ.arrs a).length = n * n) ∧
  (∀ a ∈ singletonArrays, (σ.arrs a).length = 1) ∧
  (∀ a ∈ bankArrays, (σ.arrs a).length = n * n + n + n + 1) ∧
  (∀ a ∈ queryArrays, (σ.arrs a).length = SourceColumnLP.entryCount n) ∧
  (σ.arrs "fe.allowed").length = n * n

/-- This capacity assertion is transported by the existing fixed-array
invariant, including across commands that fill the workspace. -/
theorem workspace_of_run {n B K : ℕ} {c : Com} {σ τ : Env}
    (h : Run B c σ τ K) (hσ : Workspace n σ) : Workspace n τ := by
  simpa only [Workspace, run_array_length h] using hσ

/-- The isolated workspace is initialized from capacities alone. -/
theorem workspace_init (n : ℕ) (extra : String → ℕ) (input : List ℕ) :
    Workspace n (initEnv (extentWith n extra) input) := by
  simp [Workspace, initEnv, extentWith, vectorArrays, matrixArrays,
    singletonArrays, bankArrays, queryArrays]

/-- A single fixed program computes the entire first recovery request. -/
def completeColumnQueryRAM : Com :=
  .seq (.assign "fe.n2" (.mul (.var "fe.n") (.var "fe.n")))
    (.seq RecoveryAllowedTableRAM.buildAllowedTable
      (.seq SourceColumnDerivedDataRAM.prepareColumnDerivedData
        SourceColumnLP.columnLPQueryFromDataRAM))

def completeColumnQueryCost (n H : ℕ) : ℕ :=
  4 + ((47 + 4) * (n * n) + 6) +
    SourceColumnDerivedDataRAM.prepareColumnDerivedDataCost n H +
    SourceColumnLP.columnLPQueryFromDataCost n

/-- Exact request theorem with only the represented source data as semantic
inputs. The LP is the one used by the rational completion argument. -/
theorem completeColumnQueryRAM_spec {n H : ℕ}
    (hn : 0 < n)
    (u Y : Fin n → Fin n → ℚ) (q : Fin n → ℚ) (M : ℚ)
    (hu0 : ∀ i g, 0 ≤ u i g)
    (B : ℕ) (hH : 1 ≤ H)
    (hu : ∀ i g, Height (u i g) H)
    (hY : ∀ i g, Height (Y i g) H)
    (hq : ∀ g, Height (q g) H) (hM : Height M H)
    (hDerived : SourceColumnDerivedDataRAM.WordBounds n H B)
    (hClassifier : SourceColumnLP.ColumnClassifierWidth n B)
    (hQueryHeight : SourceColumnLP.queryHeight H H
      (SourceColumnLP.priceCapHeight q H H H)
      (SourceColumnLP.budgetHeight q H) < B)
    (hCount : SourceColumnLP.entryCount n < B) :
    Spec B
      (fun σ => Represents "fe.source.u" (RationalMatrixRows.flat u) σ ∧
        Represents "fe.recovery.Y" (RationalMatrixRows.flat Y) σ ∧
        Represents "fe.recovery.q" (List.ofFn q) σ ∧
        Value "fe.column.M" M σ ∧ Workspace n σ ∧ σ.vars "fe.n" = n)
      completeColumnQueryRAM
      (fun σ τ => τ.out = σ.out ++
        Lax109476.RationalEncoding.encodeProgram
          (SourceColumnLP.program (sourceAllowedBool u q) Y q M))
      (completeColumnQueryCost n H) := by
  have hDim : n * n + n + 1 < B := by
    have := hDerived.budget.deficit.dimensions
    omega
  have hB : 1 < B := by have := hDerived.extra; nlinarith
  have hHB : H < B := by
    have hmax : H ≤ SourceColumnDerivedDataRAM.extraOperandHeight n H :=
      Nat.le_max_left _ _
    have := hDerived.extra
    nlinarith
  intro σ ⟨hUσ, hYσ, hqσ, hMσ, hWorkspaceσ, hnσ⟩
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
  have hWorkspaceθ := workspace_of_run hPrepareAllowed hWorkspaceσ
  have hYθ := Lax109476Proofs.RamEllipsoidUpdate.represents_frame hPrepareAllowed
    "fe.recovery.Y" _ hYσ (by decide) (by decide) (by decide)
  have hMθ : Value "fe.column.M" M θ := by
    simpa only [Value,
      hPrepareAllowed.frame_var ("fe.column.M" ++ ".s") (by decide),
      hPrepareAllowed.frame_var ("fe.column.M" ++ ".n") (by decide),
      hPrepareAllowed.frame_var ("fe.column.M" ++ ".d") (by decide)] using hMσ
  obtain ⟨ξ, hDerivedData, hCapsξ, hBudgetξ, hYξ, hqξ, hnξ, hn2ξ⟩ :=
    (SourceColumnDerivedDataRAM.prepareColumnDerivedData_spec Y q M B
      hH hY hq hM hDerived)
      θ (by
        rcases hWorkspaceθ with ⟨hv, hm, hs, hb, hquery, ha⟩
        simp only [vectorArrays, matrixArrays, singletonArrays,
          List.mem_cons, List.mem_singleton] at hv hm hs
        exact ⟨hYθ, hContextθ.2.1, hMθ,
          hv _ (by simp), hv _ (by simp), hv _ (by simp),
          hv _ (by simp), hv _ (by simp), hv _ (by simp),
          hv _ (by simp), hv _ (by simp), hv _ (by simp),
          hm _ (by simp), hm _ (by simp), hm _ (by simp),
          hv _ (by simp), hv _ (by simp), hv _ (by simp),
          hv _ (by simp), hv _ (by simp), hv _ (by simp),
          hv _ (by simp), hv _ (by simp), hv _ (by simp),
          hs _ (by simp), hs _ (by simp), hs _ (by simp), hContextθ.2.2.1⟩)
  have hWorkspaceξ := workspace_of_run hDerivedData hWorkspaceθ
  have hAllowedξ : ξ.arrs "fe.allowed" =
      SupportCorrectionLP.allowedWordArray (sourceAllowedBool u q) :=
    (hDerivedData.frame_arr "fe.allowed" (by decide)).trans hAllowedθ
  obtain ⟨τ, hQuery, hOut⟩ :=
    (SourceColumnLP.columnLPQueryFromDataRAM_spec
      (sourceAllowedBool u q) Y q M B hClassifier hQueryHeight hCount hY hq hM)
      ξ (by
        rcases hWorkspaceξ with ⟨hv, hm, hs, hb, hquery, ha⟩
        exact ⟨hYξ, hqξ, hCapsξ, hBudgetξ, hAllowedξ,
          hb _ (by simp [bankArrays]), hb _ (by simp [bankArrays]),
          hb _ (by simp [bankArrays]),
          hquery _ (by simp [queryArrays]), hquery _ (by simp [queryArrays]),
          hquery _ (by simp [queryArrays]), hnξ⟩)
  have hPreparation := hSetSquare.seq (hAllowed.seq hDerivedData)
  refine ⟨τ, ?_, ?_⟩
  · simpa [completeColumnQueryRAM, completeColumnQueryCost, Nat.add_assoc] using
      hSetSquare.seq (hAllowed.seq (hDerivedData.seq hQuery))
  · change τ.out = σ.out ++ Lax109476.RationalEncoding.encodeProgram _
    exact hOut.trans (congrArg (· ++ Lax109476.RationalEncoding.encodeProgram
      (SourceColumnLP.program (sourceAllowedBool u q) Y q M)) (hPreparation.out_eq (by decide)))

end SourceColumnCompleteQueryRAM
end FairDivision.FE.Hardness
