import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryDataPortsRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLPCompleteQueryRAM
import Mathlib.Tactic

/-!
# Initialized column-completion LP query

Read the literal source utilities, retained allocation, prices and cap;
construct all allowed-edge bits, deficits, surplus budgets and row
expenditure caps; emit the exact first recovery LP. Source and workspace
arrays all start with ordinary zero memory.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SourceColumnFreshQueryRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476.RationalEncoding
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RationalArithmeticBounds
open RecoveryDataPortsRAM

/-- Source utilities are nonnegative; the reader's dimension is positive. -/
def Input := {a : RecoveryDataPortsRAM.Input // ∀ i g, 0 ≤ a.market.1.values i g}

def words (a : Input) : List ℕ := CommonPriceInputRAM.words a.1

def queryWords (a : Input) : List ℕ :=
  encodeProgram (SourceColumnLP.program (sourceAllowedBool a.1.market.1.values a.1.alpha)
    a.1.market.1.allocation a.1.alpha (capValue a.1))

def extent (a : Input) : String → ℕ :=
  SourceColumnCompleteQueryRAM.extentWith a.1.market.1.agents
    (RecoveryDataPortsRAM.extent a.1.market.1.agents)

def program : Com :=
  .seq RecoveryDataPortsRAM.program SourceColumnCompleteQueryRAM.completeColumnQueryRAM

def programCost (n H : ℕ) : ℕ :=
  RecoveryDataPortsRAM.programCost n H + SourceColumnCompleteQueryRAM.completeColumnQueryCost n H

private theorem source_capacities (a : Input) (input : List ℕ) :
    RecoveryDataPortsRAM.Capacities a.1.market.1.agents (initEnv (extent a) input) := by
  simp [RecoveryDataPortsRAM.Capacities, initEnv, extent,
    RecoveryDataPortsRAM.extent, RecoveryDataPortsRAM.sourceMatrixArrays,
    RecoveryDataPortsRAM.sourceVectorArrays,
    SourceColumnCompleteQueryRAM.extentWith, SourceColumnCompleteQueryRAM.vectorArrays,
    SourceColumnCompleteQueryRAM.matrixArrays, SourceColumnCompleteQueryRAM.singletonArrays,
    SourceColumnCompleteQueryRAM.bankArrays, SourceColumnCompleteQueryRAM.queryArrays]

/-- Exact actual request from literal data and zero initialized storage. -/
theorem from_initEnv (a : Input) (B H : ℕ) (hH : 1 ≤ H)
    (hLength : (words a).length < B) (hWords : ∀ u ∈ words a, u ≤ H)
    (hDerived : SourceColumnDerivedDataRAM.WordBounds a.1.market.1.agents H B)
    (hClassifier : SourceColumnLP.ColumnClassifierWidth a.1.market.1.agents B)
    (hQueryHeight : SourceColumnLP.queryHeight H H
      (SourceColumnLP.priceCapHeight a.1.alpha H H H)
      (SourceColumnLP.budgetHeight a.1.alpha H) < B)
    (hCount : SourceColumnLP.entryCount a.1.market.1.agents < B) :
    ∃ τ, Run B program (initEnv (extent a) ((words a).length :: words a)) τ
      (programCost a.1.market.1.agents H) ∧ τ.out = queryWords a := by
  let n := a.1.market.1.agents
  have hB : 2 < B := by have := hDerived.extra; nlinarith
  have hDim : n * n + n + 1 < B := by
    have := hDerived.budget.deficit.dimensions
    dsimp [n]
    omega
  have hHB : H < B := by
    have hMax : H ≤ SourceColumnDerivedDataRAM.extraOperandHeight n H := Nat.le_max_left _ _
    have := hDerived.extra
    nlinarith
  rcases CommonPriceInputRAM.heights a.1 H hWords with ⟨hu, hY, hq, hXi⟩
  let σ := initEnv (extent a) ((words a).length :: words a)
  have hBounded : σ.InpBounded B := by
    intro u hu
    simp only [σ, initEnv, List.mem_cons] at hu
    exact hu.elim (fun h => h ▸ hLength) (fun h => (hWords u h).trans_lt hHB)
  obtain ⟨υ, hRead, ⟨hU, hYυ, hQ, hM, hnυ, _⟩, _, hOutυ⟩ :=
    (RecoveryDataPortsRAM.program_spec a.1 B H hB hHB hH hDim hLength hWords)
      σ ⟨rfl, hBounded, source_capacities a _⟩
  have hWorkspaceσ : SourceColumnCompleteQueryRAM.Workspace n σ :=
    SourceColumnCompleteQueryRAM.workspace_init n (RecoveryDataPortsRAM.extent n) _
  have hWorkspaceυ := SourceColumnCompleteQueryRAM.workspace_of_run hRead hWorkspaceσ
  obtain ⟨τ, hQuery, hOutτ⟩ :=
    (SourceColumnCompleteQueryRAM.completeColumnQueryRAM_spec a.1.market.2
      a.1.market.1.values a.1.market.1.allocation a.1.alpha (capValue a.1)
      a.2 B hH hu hY hq (hXi _) hDerived hClassifier hQueryHeight hCount)
      υ ⟨hU, hYυ, hQ, hM, hWorkspaceυ, hnυ⟩
  refine ⟨τ, by simpa [program, programCost] using hRead.seq hQuery, ?_⟩
  simpa [hOutυ, σ, initEnv, queryWords] using hOutτ

end SourceColumnFreshQueryRAM
end FairDivision.FE.Hardness
