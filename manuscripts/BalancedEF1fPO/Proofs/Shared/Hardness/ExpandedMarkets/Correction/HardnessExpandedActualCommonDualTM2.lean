import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLPFreshQueryTM2
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonDualFrameTM2
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedComputedCommonDual
import ArithmeticPrograms.WordPrograms.TypedExactLPCall
import FairDivision.Computation.Optimization.Convexity.PolytimeDomainTransport
import Mathlib.Tactic

/-!
# Actual common-gain solve and dual extraction in polynomial bit time

The input contains the literal square market and matching allocation.
One concrete query producer computes every LP coefficient; the published
exact solver returns its certificate; the concrete frame parser retains
the original matrices and emits the solver's actual welfare weights and
row potentials. Feasibility and boundedness ensure the parser's optimal
branch. They do not supply a dual vector to the machine.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ActualCommonDualTM2

open RationalCommonLP
open Lax109476.RationalEncoding Lax109476.RationalCertificates
open Lax759944.BinaryWordEncoding
open FairDivision.Optimization
open FairDivision.Optimization.FiniteTM2
open FairDivision.Optimization.PolytimeDomainTransport

/-- Proof properties constrain the domain and have no tape encoding. -/
structure Input where
  market : CommonLPFreshQueryResources.Domain
  unitValues : ∀ i g,
    0 ≤ (market.1.values i g : ℝ) ∧ (market.1.values i g : ℝ) ≤ 1
  matching : IsMatchingFractional (fun i g => (market.1.allocation i g : ℝ))

structure Reply (a : Input) where
  primal : Fin (Fintype.card (CommonLPVar a.market.1.agents)) → ℚ
  dual : Fin (Fintype.card (CommonLPRow a.market.1.agents)) → ℚ
  words_eq : Lax109476Proofs.RamUniformSolver.solve
      (encodeProgram (RationalCommonLP.program a.market.1.values a.market.1.allocation)) =
    encodeCertificate (.optimal primal dual)
  valid : IsValidCertificate
    (RationalCommonLP.program a.market.1.values a.market.1.allocation) (.optimal primal dual)

private theorem reply_nonempty (a : Input) : Nonempty (Reply a) := by
  obtain ⟨primal, dual, hWords, hValid⟩ := solve_commonLP_optimal
    a.market.2 a.market.1.values a.market.1.allocation a.unitValues a.matching
  exact ⟨⟨primal, dual, hWords, hValid⟩⟩

/-- This is only a typed name for the uniquely decoded actual reply.
The machine obtains it by running the exact solver and reading its tape. -/
noncomputable def actualReply (a : Input) : Reply a := Classical.choice (reply_nonempty a)

noncomputable def parserInput (a : Input) : CommonDualFrameRAM.Input :=
  ⟨a.market.1, (actualReply a).primal, (actualReply a).dual⟩

def inputWords (a : Input) : List ℕ := CommonLPFreshQueryTM2.inputWords a.market

def queryWords (a : Input) : List ℕ := CommonLPFreshQueryTM2.resultWords a.market

noncomputable def answerWords (a : Input) : List ℕ := CommonDualFrameRAM.answer (parserInput a)

/-- The physical parser input is exactly the retained source followed
by this particular solver reply. -/
theorem frame_eq (a : Input) :
    CommonDualFrameRAM.words (parserInput a) =
      TypedExactLPCall.frame inputWords queryWords a := by
  simp only [CommonDualFrameRAM.words, parserInput, TypedExactLPCall.frame,
    inputWords, queryWords, CommonLPFreshQueryTM2.inputWords,
    CommonLPFreshQueryTM2.resultWords, (actualReply a).words_eq] <;> rfl

/-- All query construction, actual LP solving and actual dual parsing
are included in this one uniform finite polynomial computer. -/
theorem actual_dual_finiteTuringPolytime :
    FinitePolytime (fun a : Input => encode (inputWords a)) encode answerWords := by
  have hQuery : FinitePolytime (fun a : Input => encode (inputWords a)) encode queryWords := by
    change FinitePolytime
      (fun a : Input => encode (CommonLPFreshQueryTM2.inputWords a.market))
      encode (fun a : Input => CommonLPFreshQueryTM2.resultWords a.market)
    exact finiteReindex CommonLPFreshQueryTM2.query_finiteTuringPolytime Input.market
  have hParser := finiteReindex CommonDualFrameTM2.parser_finiteTuringPolytime parserInput
  have hParserInput :
      (fun a : Input => encode (CommonDualFrameRAM.words (parserInput a))) =
        (fun a : Input => encode (TypedExactLPCall.frame inputWords queryWords a)) := by
    funext a
    rw [frame_eq]
  change FinitePolytime (fun a : Input => encode (CommonDualFrameRAM.words (parserInput a)))
    encode answerWords at hParser
  rw [hParserInput] at hParser
  exact TypedExactLPCall.finitePolytime inputWords queryWords answerWords hQuery hParser

/-- Its emitted dual is the value returned by the manuscript's actual
solver decoder, so subsequent deterministic recovery uses these data. -/
theorem actualCommonDual_eq (a : Input) :
    actualCommonDual? a.market.1.values a.market.1.allocation = some (actualReply a).dual := by
  simp [actualCommonDual?, (actualReply a).words_eq,
    LaxCertificateDecoder.readCertificate_encode]

/-- The source word retained for the next arithmetic stage contains
precisely the actual weights and potentials, with both original matrices. -/
theorem answerWords_eq (a : Input) :
    answerWords a = inputWords a ++ encodeVector (weight (actualReply a).dual) ++
      encodeVector (potential (actualReply a).dual) := rfl

/-- The exact data just emitted satisfy the manuscript's complete
common-dual support, normalization and slack conclusions. -/
theorem emitted_dual_correct (a : Input) :
    IsComputedCommonDual a.market.2 a.market.1.values a.market.1.allocation (actualReply a).dual := by
  apply computedCommonDual_of_actual_reply a.market.2 a.market.1.values a.market.1.allocation
    a.unitValues a.matching (actualReply a).primal (actualReply a).dual
  simp [(actualReply a).words_eq, LaxCertificateDecoder.readCertificate_encode]

end ActualCommonDualTM2
end FairDivision.FE.Hardness
