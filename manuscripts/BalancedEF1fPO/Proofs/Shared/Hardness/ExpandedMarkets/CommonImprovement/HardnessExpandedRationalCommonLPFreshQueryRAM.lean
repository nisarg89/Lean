import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalMarketInputRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLPQueryFromMatricesRAM
import ArithmeticPrograms.RAM.RAMArrayLengthPreservation
import Mathlib.Tactic

/-!
# Initialized common-gain query from a literal market/allocation word

This standalone physical query stage begins with zero memory and the
canonical value/allocation word. It reads both matrices, calculates
incumbent utilities and the coefficient bank, and writes the exact
rational program passed to the published LP solver. Separate stages
may therefore use their own fixed source-bank capacities.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CommonLPFreshQueryRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamDotProduct
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.FE.RAMArrayLengthPreservation

private def sourceArrays : List String :=
  ["fe.recovery.w.s", "fe.recovery.w.n", "fe.recovery.w.d",
    "fe.recovery.x.s", "fe.recovery.x.n", "fe.recovery.x.d"]

private def bankArrays : List String :=
  ["fe.pareto.bank.s", "fe.pareto.bank.n", "fe.pareto.bank.d"]

private def rowArrays : List String :=
  ["fe.common.xrow.s", "fe.common.xrow.n", "fe.common.xrow.d"]

private def queryArrays : List String :=
  ["fe.common.lp.s", "fe.common.lp.n", "fe.common.lp.d"]

/-- Physical capacities for this isolated common-gain query stage. -/
def extent (A : ℕ) (name : String) : ℕ :=
  if name ∈ sourceArrays then A * A
  else if name ∈ bankArrays then A * A + A
  else if name ∈ rowArrays then A
  else if name ∈ queryArrays then RationalCommonLP.entryCount A
  else 0

/-- Parsing and exact request production are both part of this one fixed command. -/
def program : Com :=
  .seq RationalMarketInputRAM.program RationalCommonLP.commonLPQueryFromMatricesRAM

def programCost (A H M : ℕ) : ℕ :=
  RationalMarketInputRAM.programCost A M + RationalCommonLP.commonLPQueryFromMatricesCost A H

/-- The source stage consumes literal matrices, not represented arrays
provided by an external semantic oracle. -/
theorem from_initEnv {H : ℕ}
    (a : RationalMarketInputRAM.Input) (B M : ℕ)
    (hWidth : RationalCommonLP.CommonClassifierWidth a.agents B)
    (hB : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hH : 1 ≤ H)
    (hw : ∀ i g, Height (a.values i g) H)
    (hx : ∀ i g, Height (a.allocation i g) H)
    (hLength : (RationalMarketInputRAM.words a).length < B)
    (hWords : ∀ u ∈ RationalMarketInputRAM.words a, u ≤ M)
    (hArithmetic : 2 * (cap a.agents H) ^ 2 + 3 < B)
    (hHeight : RationalCommonLP.queryHeight a.agents H < B)
    (hCount : RationalCommonLP.entryCount a.agents < B) :
    ∃ τ, Run B program
      (initEnv (extent a.agents)
        ((RationalMarketInputRAM.words a).length :: RationalMarketInputRAM.words a))
      τ (programCost a.agents H M) ∧
      τ.out = Lax109476.RationalEncoding.encodeProgram
        (RationalCommonLP.program a.values a.allocation) := by
  have hDim : a.agents * a.agents + a.agents + 1 < B := by
    nlinarith [hWidth.bound]
  let σ := initEnv (extent a.agents)
    ((RationalMarketInputRAM.words a).length :: RationalMarketInputRAM.words a)
  have hInputBounded : σ.InpBounded B := by
    intro u hu
    simp only [σ, initEnv, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact hLength
    · exact (hWords u hu).trans_lt hMB
  have hSourceCapacity (name : String) (hname : name ∈ sourceArrays) :
      (σ.arrs name).length = a.agents * a.agents := by
    simp [σ, initEnv, extent, hname]
  obtain ⟨υ, hInput, hW, hX, hAυ, _, _, hOutυ⟩ :=
    (RationalMarketInputRAM.program_spec a B M hB hMB hM hDim hLength hWords)
      σ ⟨rfl, hInputBounded, by simpa [sourceArrays] using hSourceCapacity⟩
  have hBank (name : String) (hname : name ∈ bankArrays) :
      (υ.arrs name).length = a.agents * a.agents + a.agents := by
    rw [run_array_length hInput name]
    simp only [bankArrays, List.mem_cons, List.not_mem_nil, or_false] at hname
    rcases hname with h | h | h <;> subst name <;> simp [σ, initEnv, extent, sourceArrays, bankArrays]
  have hRow (name : String) (hname : name ∈ rowArrays) :
      (υ.arrs name).length = a.agents := by
    rw [run_array_length hInput name]
    simp only [rowArrays, List.mem_cons, List.not_mem_nil, or_false] at hname
    rcases hname with h | h | h <;> subst name <;>
      simp [σ, initEnv, extent, sourceArrays, bankArrays, rowArrays]
  have hQuery (name : String) (hname : name ∈ queryArrays) :
      (υ.arrs name).length = RationalCommonLP.entryCount a.agents := by
    rw [run_array_length hInput name]
    simp only [queryArrays, List.mem_cons, List.not_mem_nil, or_false] at hname
    rcases hname with h | h | h <;> subst name <;>
      simp [σ, initEnv, extent, sourceArrays, bankArrays, rowArrays, queryArrays]
  obtain ⟨τ, hRequest, hOutput⟩ :=
    (RationalCommonLP.commonLPQueryFromMatricesRAM_spec a.values a.allocation B
      hWidth hH hw hx hArithmetic hHeight hCount)
      υ ⟨hW, hX,
        hBank _ (by simp [bankArrays]), hBank _ (by simp [bankArrays]), hBank _ (by simp [bankArrays]),
        hRow _ (by simp [rowArrays]), hRow _ (by simp [rowArrays]), hRow _ (by simp [rowArrays]),
        hQuery _ (by simp [queryArrays]), hQuery _ (by simp [queryArrays]), hQuery _ (by simp [queryArrays]), hAυ⟩
  refine ⟨τ, by simpa [program, programCost] using hInput.seq hRequest, ?_⟩
  simpa [hOutυ, σ, initEnv] using hOutput

end CommonLPFreshQueryRAM
end FairDivision.FE.Hardness
