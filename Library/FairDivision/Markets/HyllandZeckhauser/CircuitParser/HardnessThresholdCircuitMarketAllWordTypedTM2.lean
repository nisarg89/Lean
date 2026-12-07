import ArithmeticPrograms.Machines.LaxFiniteSubstitution
import FairDivision.Computation.Optimization.Convexity.PolytimeDomainTransport
import FairDivision.Markets.HyllandZeckhauser.CircuitGraph.HardnessThresholdCircuitTotalGraphTM2
import FairDivision.Markets.HyllandZeckhauser.Market.GraphInput.HardnessMarketTotalGraphOptionTM2
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketWordDefaultBranches
import FairDivision.Markets.HyllandZeckhauser.CircuitGraph.HardnessThresholdCircuitTotalGraphMarketTransfer
import Lax218471Proofs.Combinators
import Mathlib.Tactic

/-!
# All-word circuit-to-market finite-machine composition

The total circuit machine emits either the empty graph word or a
canonical dense graph word. We present that exact output as an option
job for the single total market machine, then compose the two finite
machines. Malformed source words and degree-invalid graphs retain the
public empty default.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitMarketAllWordTypedTM2

open CircuitTotalGraphRAMExecution
open MarketTotalGraphOptionInitialRAM
open LiteralBitEmitterRAM
open Lax759944.BinaryWordEncoding

variable (s : ThresholdMarketScale)

/-- A semantic index for the graph-or-empty word actually emitted by
the first fixed finite machine. The index is used only in its proof
contract; neither machine receives it as an oracle. -/
noncomputable def graphOptionJob
    (bits : List Bool) :
    MarketTotalGraphOptionInitialRAM.Job := by
  classical
  exact if h : ∃ j : MarketGuardedGraphTM2.Job,
      totalGraphOutputWords bits =
        MarketGuardedGraphTM2.inputWords j then
    some (Classical.choose h)
  else none

theorem graphOutput_eq_optionInput
    (bits : List Bool) :
    totalGraphOutputWords bits =
      inputWords (graphOptionJob bits) := by
  classical
  by_cases h : ∃ j : MarketGuardedGraphTM2.Job,
      totalGraphOutputWords bits =
        MarketGuardedGraphTM2.inputWords j
  · simpa only [graphOptionJob, dite_eq_left h, inputWords] using Classical.choose_spec h
  · have hresult :=
      (Classical.choose_spec
        (totalCircuitGraph_initial_run bits)).2
    rcases hresult with hbad | hgood
    · rw [graphOptionJob, dite_eq_right h]
      change (Classical.choose (totalCircuitGraph_initial_run bits)).out = []
      exact hbad.2
    · rcases hgood with
        ⟨n, m, C, _, _, hout⟩
      let j : MarketGuardedGraphTM2.Job := ⟨n + m * 4, thresholdGraphOfPureCircuit C⟩
      exact False.elim (h ⟨j, hout⟩)

/-- Typed output relabeling keeps the actual graph machine's finite alphabets. -/
theorem graphAsOption_finitePolytime :
    FairDivision.Optimization.FiniteTM2.FinitePolytime
      (fun bits : List Bool => encode (bitWords bits))
      (fun j : MarketTotalGraphOptionInitialRAM.Job => encode (inputWords j)) graphOptionJob := by
  exact FairDivision.Optimization.PolytimeDomainTransport.finiteChangeOutput
    CircuitTotalGraphTM2.allWordGraph_finitePolytime
    (fun bits => congrArg encode (graphOutput_eq_optionInput bits))

noncomputable def graphAsOptionFiniteComputer :
    FairDivision.Optimization.FiniteTM2.FiniteComputer
      (fun bits : List Bool => encode (bitWords bits))
      (fun j : MarketTotalGraphOptionInitialRAM.Job => encode (inputWords j)) graphOptionJob :=
  Classical.choice graphAsOption_finitePolytime

noncomputable def graphAsOptionTM2 :
    Turing.TM2ComputableInPolyTime
      (fun bits : List Bool => encode (bitWords bits))
      (fun j : MarketTotalGraphOptionInitialRAM.Job => encode (inputWords j)) graphOptionJob :=
  graphAsOptionFiniteComputer.toTM2ComputableInPolyTime

/-- Compose the two concrete finite machines, preserving both witnesses. -/
theorem allWordCircuitMarket_finitePolytime :
    FairDivision.Optimization.FiniteTM2.FinitePolytime
      (fun bits : List Bool => encode (bitWords bits)) encode (outputWords s ∘ graphOptionJob) :=
  graphAsOption_finitePolytime.comp
    (MarketTotalGraphOptionTM2.totalGraphOptionMarket_finitePolytime s)

/-- Existing public API is the forgetful form of the finite composition. -/
theorem allWordCircuitMarketTM2 :
    Nonempty (Turing.TM2ComputableInPolyTime
      (fun bits : List Bool => encode (bitWords bits)) encode (outputWords s ∘ graphOptionJob)) :=
  (allWordCircuitMarket_finitePolytime s).toPolytime

/-- The composed numeric output agrees with the public semantic market
map applied to the first machine's graph output. -/
theorem allWordCircuitMarketTM2_output
    (bits : List Bool) :
    (outputWords s ∘ graphOptionJob) bits =
      bitWords
        (thresholdGraphWordToOffsetHZMarketWord s
          (match graphOptionJob bits with
            | none => []
            | some j => thresholdGraphBits j.graph)) := by
  cases h : graphOptionJob bits with
  | none =>
      simp [outputWords, marketWord_empty, h, bitWords]
  | some j =>
      by_cases hG : j.graph.IsAdmissible
      · have hdecode :=
          decodeThresholdGraphPrefix_append
            j.graph []
        have hn :=
          thresholdGraphBits_vertex_le_length
            j.graph
        rw [marketWord_of_complete_admissible
          s (thresholdGraphBits j.graph)
          j.graph hG hn
          (by simpa using hdecode)]
        simp [outputWords,
          MarketGuardedGraphTM2.outputWords, h, hG]
      · have hdecode :=
          decodeThresholdGraphPrefix_append
            j.graph []
        rw [marketWord_default_of_nonadmissible
          s (thresholdGraphBits j.graph)
          j.graph hG
          (by simpa using hdecode)]
        simp [outputWords,
          MarketGuardedGraphTM2.outputWords, h, hG, bitWords]

end CircuitMarketAllWordTypedTM2
end FairDivision.FE.Hardness
