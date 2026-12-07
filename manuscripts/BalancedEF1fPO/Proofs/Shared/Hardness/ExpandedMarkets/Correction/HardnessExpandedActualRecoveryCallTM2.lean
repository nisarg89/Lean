import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryQueryTM2
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryPrimalFrameTM2
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLPSolver
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedSupportCorrectionLPSolver
import ArithmeticPrograms.WordPrograms.TypedExactLPCall
import ArithmeticPrograms.LinearProgramming.LaxZeroObjectiveFeasibleSolver
import FairDivision.Computation.Optimization.Convexity.PolytimeDomainTransport
import Mathlib.Tactic

/-!
# Both actual recovery LP calls in polynomial bit time

Each call includes literal data parsing, every coefficient and budget,
the published exact rational LP solver, exact optimal-primal parsing
and context-retaining output. Feasibility is a mathematical property
of the source domain; it supplies no runtime oracle or answer data.
Both calls use the same physical primal reader and typed call wrapper.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ActualRecoveryCallTM2

open RecoveryPrimalFrameRAM
open FairDivision.Optimization
open FairDivision.Optimization.FiniteTM2
open FairDivision.Optimization.PolytimeDomainTransport
open Lax109476.LinearProgram Lax109476.RationalCertificates
open Lax109476.RationalEncoding
open Lax759944.BinaryWordEncoding

abbrev Data := RecoveryQueryExpressions.Input

def lp (kind : Kind) (a : Data) : Program ℚ
    (rows kind a.1.market.1.agents) (cols kind a.1.market.1.agents) :=
  match kind with
  | .column => SourceColumnLP.program (sourceAllowedBool a.1.market.1.values a.1.alpha)
      a.1.market.1.allocation a.1.alpha (RecoveryDataPortsRAM.capValue a.1)
  | .correction => SupportCorrectionLP.program (sourceAllowedBool a.1.market.1.values a.1.alpha)
      a.1.market.1.allocation (SupportCorrectionLP.correctionBudget a.1.market.1.allocation)

structure Input (kind : Kind) where
  data : Data
  feasible : ∃ z, PrimalFeasible (lp kind data) z

structure Reply {kind : Kind} (a : Input kind) where
  primal : Fin (cols kind a.data.1.market.1.agents) → ℚ
  dual : Fin (rows kind a.data.1.market.1.agents) → ℚ
  words_eq : Lax109476Proofs.RamUniformSolver.solve (encodeProgram (lp kind a.data)) =
    encodeCertificate (.optimal primal dual)
  valid : IsValidCertificate (lp kind a.data) (.optimal primal dual)

private theorem reply_nonempty {kind : Kind} (a : Input kind) : Nonempty (Reply a) := by
  have hZero : ∀ j, (lp kind a.data).c j = 0 := by
    cases kind <;> intro j <;> rfl
  obtain ⟨primal, dual, hWords, hValid⟩ :=
    solve_zero_objective_optimal_of_feasible (lp kind a.data) hZero a.feasible
  exact ⟨⟨primal, dual, hWords, hValid⟩⟩

/-- A typed name for the particular certificate encoded by the actual
solver. The physical call obtains these coordinates by parsing its reply. -/
noncomputable def actualReply {kind : Kind} (a : Input kind) : Reply a :=
  Classical.choice (reply_nonempty a)

noncomputable def parserInput {kind : Kind} (a : Input kind) : RecoveryPrimalFrameRAM.Input kind :=
  ⟨a.data.1, (actualReply a).primal, (actualReply a).dual⟩

noncomputable def outputData {kind : Kind} (a : Input kind) : Data :=
  ⟨RecoveryPrimalFrameRAM.updated (parserInput a), by simpa [RecoveryPrimalFrameRAM.updated, parserInput] using a.data.2⟩

def inputWords {kind : Kind} (a : Input kind) : List ℕ := CommonPriceInputRAM.words a.data.1

def queryWords {kind : Kind} (a : Input kind) : List ℕ := encodeProgram (lp kind a.data)

noncomputable def answerWords {kind : Kind} (a : Input kind) : List ℕ :=
  CommonPriceInputRAM.words (outputData a).1

/-- The typed physical query is exactly the fixed recovery LP request. -/
theorem query_finiteTuringPolytime (kind : Kind) :
    FinitePolytime (fun a : Input kind => encode (inputWords a)) encode queryWords := by
  cases kind
  · change FinitePolytime
      (fun a : Input .column => encode (SourceColumnFreshQueryRAM.words a.data))
      encode (fun a : Input .column => SourceColumnFreshQueryRAM.queryWords a.data)
    exact finiteReindex RecoveryQueryTM2.column_query_finiteTuringPolytime Input.data
  · change FinitePolytime
      (fun a : Input .correction => encode (SupportCorrectionFreshQueryRAM.words a.data))
      encode (fun a : Input .correction => SupportCorrectionFreshQueryRAM.queryWords a.data)
    exact finiteReindex RecoveryQueryTM2.correction_query_finiteTuringPolytime Input.data

theorem frame_eq {kind : Kind} (a : Input kind) :
    RecoveryPrimalFrameRAM.words (parserInput a) =
      TypedExactLPCall.frame inputWords queryWords a := by
  simp only [RecoveryPrimalFrameRAM.words, parserInput, TypedExactLPCall.frame,
    inputWords, queryWords, (actualReply a).words_eq]

/-- This theorem supplies a concrete finite polynomial machine, with
all source preparation and reply parsing included, for either call. -/
theorem call_finiteTuringPolytime (kind : Kind) :
    FinitePolytime (fun a : Input kind => encode (inputWords a)) encode answerWords := by
  have hParser := finiteReindex (RecoveryPrimalFrameTM2.parser_finiteTuringPolytime kind) parserInput
  have hInput :
      (fun a : Input kind => encode (RecoveryPrimalFrameRAM.words (parserInput a))) =
      (fun a : Input kind => encode (TypedExactLPCall.frame inputWords queryWords a)) := by
    funext a
    rw [frame_eq]
  change FinitePolytime
    (fun a : Input kind => encode (RecoveryPrimalFrameRAM.words (parserInput a))) encode answerWords at hParser
  rw [hInput] at hParser
  exact TypedExactLPCall.finitePolytime inputWords queryWords answerWords
    (query_finiteTuringPolytime kind) hParser

/-- The output can directly be interpreted as the next call's source
record without changing the physical machine or its encoding. -/
theorem call_data_finiteTuringPolytime (kind : Kind) :
    FinitePolytime (fun a : Input kind => encode (inputWords a))
      (fun a : Data => encode (CommonPriceInputRAM.words a.1)) outputData :=
  finiteChangeOutput (call_finiteTuringPolytime kind) (fun _ => rfl)

/-- Column completion returns exactly the matrix decoded by the
manuscript's actual solver-based answer function. -/
theorem solveColumn_eq (a : Input .column) :
    SourceColumnLP.solveColumn? (sourceAllowedBool a.data.1.market.1.values a.data.1.alpha)
      a.data.1.market.1.allocation a.data.1.alpha (RecoveryDataPortsRAM.capValue a.data.1) =
      some (outputData a).1.market.1.allocation := by
  simp only [SourceColumnLP.solveColumn?]
  rw [show Lax109476Proofs.RamUniformSolver.solve
      (encodeProgram (SourceColumnLP.program (sourceAllowedBool a.data.1.market.1.values a.data.1.alpha)
        a.data.1.market.1.allocation a.data.1.alpha (RecoveryDataPortsRAM.capValue a.data.1))) =
      encodeCertificate (.optimal (actualReply a).primal (actualReply a).dual) from (actualReply a).words_eq]
  have hDecoded : LaxCertificateDecoder.readCertificate
      (Fintype.card (SourceColumnLP.Constraint a.data.1.market.1.agents))
      (Fintype.card (SourceColumnLP.Variable a.data.1.market.1.agents))
      (encodeCertificate (.optimal (actualReply a).primal (actualReply a).dual)) =
        some (.optimal (actualReply a).primal (actualReply a).dual) :=
    LaxCertificateDecoder.readCertificate_encode (.optimal (actualReply a).primal (actualReply a).dual)
  rw [hDecoded]
  exact congrArg some (RecoveryPrimalFrameRAM.allocation_column (parserInput a)).symm

/-- Likewise the second call is the literal supported-correction answer. -/
theorem solveCorrection_eq (a : Input .correction) :
    SupportCorrectionLP.solveCorrection? (sourceAllowedBool a.data.1.market.1.values a.data.1.alpha)
      a.data.1.market.1.allocation (SupportCorrectionLP.correctionBudget a.data.1.market.1.allocation) =
      some (outputData a).1.market.1.allocation := by
  simp only [SupportCorrectionLP.solveCorrection?]
  rw [show Lax109476Proofs.RamUniformSolver.solve
      (encodeProgram (SupportCorrectionLP.program (sourceAllowedBool a.data.1.market.1.values a.data.1.alpha)
        a.data.1.market.1.allocation (SupportCorrectionLP.correctionBudget a.data.1.market.1.allocation))) =
      encodeCertificate (.optimal (actualReply a).primal (actualReply a).dual) from (actualReply a).words_eq]
  have hDecoded : LaxCertificateDecoder.readCertificate
      (Fintype.card (SupportCorrectionLP.Constraint a.data.1.market.1.agents))
      (Fintype.card (SupportCorrectionLP.Variable a.data.1.market.1.agents))
      (encodeCertificate (.optimal (actualReply a).primal (actualReply a).dual)) =
        some (.optimal (actualReply a).primal (actualReply a).dual) :=
    LaxCertificateDecoder.readCertificate_encode (.optimal (actualReply a).primal (actualReply a).dual)
  rw [hDecoded]
  exact congrArg some (RecoveryPrimalFrameRAM.allocation_correction (parserInput a)).symm

/-- All support and price inputs survive each actual call literally. -/
theorem output_context {kind : Kind} (a : Input kind) :
    (outputData a).1.market.1.values = a.data.1.market.1.values ∧
    (outputData a).1.alpha = a.data.1.alpha ∧
    (outputData a).1.xi = a.data.1.xi := ⟨rfl, rfl, rfl⟩

end ActualRecoveryCallTM2
end FairDivision.FE.Hardness
