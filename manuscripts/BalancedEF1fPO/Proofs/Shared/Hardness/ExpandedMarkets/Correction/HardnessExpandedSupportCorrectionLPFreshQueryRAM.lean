import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryDataPortsRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLPFreshQueryRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedSupportCorrectionLPCompleteQueryRAM
import Mathlib.Tactic

/-!
# Initialized support-correction LP query

Use the same literal data format as column completion. The price cap
metadata is retained but not used by this query. All support bits and
the correction distance budget are computed from source coordinates
before the exact request is serialized.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SupportCorrectionFreshQueryRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476.RationalEncoding
open Lax109476Proofs.RationalArithmeticBounds

abbrev Input := SourceColumnFreshQueryRAM.Input

def words (a : Input) : List ℕ := CommonPriceInputRAM.words a.1

def queryWords (a : Input) : List ℕ :=
  encodeProgram (SupportCorrectionLP.program (sourceAllowedBool a.1.market.1.values a.1.alpha)
    a.1.market.1.allocation (SupportCorrectionLP.correctionBudget a.1.market.1.allocation))

def extent (a : Input) : String → ℕ :=
  SupportCorrectionCompleteQueryRAM.extentWith a.1.market.1.agents
    (RecoveryDataPortsRAM.extent a.1.market.1.agents)

def program : Com :=
  .seq RecoveryDataPortsRAM.program SupportCorrectionCompleteQueryRAM.completeCorrectionQueryRAM

def programCost (n H : ℕ) : ℕ :=
  RecoveryDataPortsRAM.programCost n H + SupportCorrectionCompleteQueryRAM.completeCorrectionQueryCost n H

private theorem source_capacities (a : Input) (input : List ℕ) :
    RecoveryDataPortsRAM.Capacities a.1.market.1.agents (initEnv (extent a) input) := by
  simp [RecoveryDataPortsRAM.Capacities, initEnv, extent,
    RecoveryDataPortsRAM.extent, RecoveryDataPortsRAM.sourceMatrixArrays,
    RecoveryDataPortsRAM.sourceVectorArrays,
    SupportCorrectionCompleteQueryRAM.extentWith, SupportCorrectionCompleteQueryRAM.vectorArrays,
    SupportCorrectionCompleteQueryRAM.matrixArrays, SupportCorrectionCompleteQueryRAM.singletonArrays,
    SupportCorrectionCompleteQueryRAM.bankArrays, SupportCorrectionCompleteQueryRAM.queryArrays]

/-- Full physical correction request from ordinary input and zero memory. -/
theorem from_initEnv (a : Input) (B H : ℕ) (hH : 1 ≤ H)
    (hLength : (words a).length < B) (hWords : ∀ u ∈ words a, u ≤ H)
    (hBudgetWidth : RecoveryCorrectionBudgetRAM.WordBounds a.1.market.1.agents H B)
    (hClassifier : SupportCorrectionLP.CorrectionClassifierWidth a.1.market.1.agents B)
    (hHeight : SupportCorrectionLP.queryHeight H
      (RecoveryCorrectionBudgetRAM.operandHeight a.1.market.1.agents H *
        RecoveryCorrectionBudgetRAM.operandHeight a.1.market.1.agents H) < B)
    (hCount : SupportCorrectionLP.entryCount a.1.market.1.agents < B) :
    ∃ τ, Run B program (initEnv (extent a) ((words a).length :: words a)) τ
      (programCost a.1.market.1.agents H) ∧ τ.out = queryWords a := by
  let n := a.1.market.1.agents
  have hB : 2 < B := by have := hBudgetWidth.factor; nlinarith
  have hDim : n * n + n + 1 < B := by
    have := hBudgetWidth.surplus.dimensions
    dsimp [n]
    omega
  have hHB : H < B := by
    dsimp [SupportCorrectionLP.queryHeight] at hHeight
    omega
  rcases CommonPriceInputRAM.heights a.1 H hWords with ⟨hu, hY, hq, _⟩
  let σ := initEnv (extent a) ((words a).length :: words a)
  have hBounded : σ.InpBounded B := by
    intro u hu
    simp only [σ, initEnv, List.mem_cons] at hu
    exact hu.elim (fun h => h ▸ hLength) (fun h => (hWords u h).trans_lt hHB)
  obtain ⟨υ, hRead, ⟨hU, hYυ, hQ, _, hnυ, _⟩, _, hOutυ⟩ :=
    (RecoveryDataPortsRAM.program_spec a.1 B H hB hHB hH hDim hLength hWords)
      σ ⟨rfl, hBounded, source_capacities a _⟩
  have hWorkspaceσ : SupportCorrectionCompleteQueryRAM.Workspace n σ :=
    SupportCorrectionCompleteQueryRAM.workspace_init n (RecoveryDataPortsRAM.extent n) _
  have hWorkspaceυ := SupportCorrectionCompleteQueryRAM.workspace_of_run hRead hWorkspaceσ
  obtain ⟨τ, hQuery, hOutτ⟩ :=
    (SupportCorrectionCompleteQueryRAM.completeCorrectionQueryRAM_spec a.1.market.2
      a.1.market.1.values a.1.market.1.allocation a.1.alpha a.2 B hH hu hY hq
      hBudgetWidth hClassifier hHeight hCount)
      υ ⟨hU, hYυ, hQ, hWorkspaceυ, hnυ⟩
  refine ⟨τ, by simpa [program, programCost] using hRead.seq hQuery, ?_⟩
  simpa [hOutυ, σ, initEnv, queryWords] using hOutτ

end SupportCorrectionFreshQueryRAM
end FairDivision.FE.Hardness
