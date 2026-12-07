import ArithmeticPrograms.Machines.FiniteTM2Polytime
import ArithmeticPrograms.Machines.LaxFiniteSubstitution
import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZPublicPairDimensionGraphPipelineTM2
import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZPublicPairDimensionGraphShape
import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZPublicPairPhaseGuardTM2
import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZPublicPairDimensionPrefixTM2
import Algorithms.Complexity.BooleanCircuits.HardnessTM2HeterogeneousComposition
import Mathlib.Tactic

/-!
# Public Boolean pair through the physical dimension/length payload

Four actual finite machines are composed: the pair frame, total
source graph producer, phase-aware marker expansion, and physical
source/guard discard with graph and answer lengths. No semantic graph
oracle is used in the machine implementation.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZPublicPairDimensionNumericPipelineTM2

open Lax759944.BinaryWordEncoding
open LiteralBitEmitterRAM
open HZBooleanPairSymbolDelimiter
open HZPublicPairDimensionGraphShape
open CircuitDimensionGraphRAMExecution

noncomputable def phaseJob
    (words : List Bool × List Bool) :
    HZPublicPairPhaseGuardTM2.Job :=
  let shape := selectedShape words.1
  ⟨words.1, shape.2.2, words.2,
    shape.1, shape.2.1⟩

noncomputable def postJob
    (words : List Bool × List Bool) :
    HZPublicPairDimensionPrefixRAMExecution.Job :=
  let shape := selectedShape words.1
  ⟨words.1, shape.2.2, words.2,
    shape.1, shape.2.1⟩

/-- Reindex the already concrete product by the original public pair.
This exposes the chosen graph output as a literal intermediate tape. -/
noncomputable def graphOnPairFiniteComputer :
    FairDivision.Optimization.FiniteTM2.FiniteComputer
      offsetHZAnswerPairBits
      (fun words : List Bool × List Bool =>
        tripleSymbols words.1
          (totalDimensionGraphOutputWords words.1)
          words.2)
      (id : (List Bool × List Bool) →
        List Bool × List Bool) := by
  let h := HZPublicPairDimensionGraphPipelineTM2.publicPairDimensionGraphFiniteComputer
  refine {
    tm := h.tm
    inputAlphabet := h.inputAlphabet
    outputAlphabet := h.outputAlphabet
    time := h.time
    outputsFun := ?_
    workingAlphabetFinite := h.workingAlphabetFinite }
  intro words
  simpa [id,
    HZPublicPairDimensionGraphProductTM2.outputSymbols,
    HZPublicPairDimensionGraphProductTM2.graphProduct]
    using h.outputsFun words

noncomputable def graphOnPairTM2 :
    Turing.TM2ComputableInPolyTime
      offsetHZAnswerPairBits
      (fun words : List Bool × List Bool =>
        tripleSymbols words.1
          (totalDimensionGraphOutputWords words.1)
          words.2)
      (id : (List Bool × List Bool) →
        List Bool × List Bool) :=
  graphOnPairFiniteComputer.toTM2ComputableInPolyTime

theorem graphOnPair_finitePolytime :
    FairDivision.Optimization.FiniteTM2.FinitePolytime
      offsetHZAnswerPairBits
      (fun words : List Bool × List Bool =>
        tripleSymbols words.1
          (totalDimensionGraphOutputWords words.1)
          words.2)
      (id : (List Bool × List Bool) →
        List Bool × List Bool) :=
  ⟨graphOnPairFiniteComputer⟩

/-- Exact graph-to-phase tape identity on every Boolean pair. The
selected shape exists even on rejected source words. -/
theorem graph_output_eq_phase_input
    (words : List Bool × List Bool) :
    tripleSymbols words.1
        (totalDimensionGraphOutputWords words.1)
        words.2 =
      HZPublicPairPhaseGuardTM2.inputSymbols
        (phaseJob words) := by
  simp [HZPublicPairPhaseGuardTM2.inputSymbols,
    phaseJob, selectedShape_spec]

/-- The fixed phase machine emits exactly the physical postprocessor's
numeric input, including the zero-size rejected case. -/
theorem phase_output_eq_post_input
    (words : List Bool × List Bool) :
    HZPublicPairPhaseGuardTM2.outputWords
        (phaseJob words) =
      HZPublicPairDimensionPrefixRAMExecution.inputWords
        (postJob words) := by
  rfl

noncomputable def phaseOnPairFiniteComputer :
    FairDivision.Optimization.FiniteTM2.FiniteComputer
      (fun words : List Bool × List Bool =>
        tripleSymbols words.1
          (totalDimensionGraphOutputWords words.1)
          words.2)
      (fun j : HZPublicPairDimensionPrefixRAMExecution.Job =>
        encode
          (HZPublicPairDimensionPrefixRAMExecution.inputWords j))
      postJob := by
  let h := HZPublicPairPhaseGuardTM2.phaseAwareGuardFiniteComputer
  refine {
    tm := h.tm
    inputAlphabet := h.inputAlphabet
    outputAlphabet := h.outputAlphabet
    time := h.time
    outputsFun := ?_
    workingAlphabetFinite := h.workingAlphabetFinite }
  intro words
  have hio := h.outputsFun (phaseJob words)
  simpa [graph_output_eq_phase_input words,
    phase_output_eq_post_input words,
    HZPublicPairPhaseGuardTM2.outputSymbols]
    using hio

noncomputable def phaseOnPairTM2 :
    Turing.TM2ComputableInPolyTime
      (fun words : List Bool × List Bool =>
        tripleSymbols words.1
          (totalDimensionGraphOutputWords words.1)
          words.2)
      (fun j : HZPublicPairDimensionPrefixRAMExecution.Job =>
        encode
          (HZPublicPairDimensionPrefixRAMExecution.inputWords j))
      postJob :=
  phaseOnPairFiniteComputer.toTM2ComputableInPolyTime

theorem phaseOnPair_finitePolytime :
    FairDivision.Optimization.FiniteTM2.FinitePolytime
      (fun words : List Bool × List Bool =>
        tripleSymbols words.1
          (totalDimensionGraphOutputWords words.1)
          words.2)
      (fun j : HZPublicPairDimensionPrefixRAMExecution.Job =>
        encode
          (HZPublicPairDimensionPrefixRAMExecution.inputWords j))
      postJob :=
  ⟨phaseOnPairFiniteComputer⟩

/-- Public Boolean pair to the exact numeric dimensions, graph
length/word, and HZ answer frame on every input word. -/
noncomputable def publicPairPhysicalPayloadFiniteComputer :
    FairDivision.Optimization.FiniteTM2.FiniteComputer
      offsetHZAnswerPairBits
      (fun y : List ℕ => encode y)
      (HZPublicPairDimensionPrefixRAMExecution.outputWords ∘
        postJob) := by
  let h₁ := TM2HeterogeneousComposition.composeFinite
    graphOnPairFiniteComputer phaseOnPairFiniteComputer
  let h₂ := TM2HeterogeneousComposition.composeFinite
    h₁ HZPublicPairDimensionPrefixTM2.dimensionPrefixPostprocessorFiniteComputer
  simpa [Function.comp_def, id] using h₂

noncomputable def publicPairPhysicalPayloadTM2 :
    Turing.TM2ComputableInPolyTime
      offsetHZAnswerPairBits
      (fun y : List ℕ => encode y)
      (HZPublicPairDimensionPrefixRAMExecution.outputWords ∘
        postJob) :=
  publicPairPhysicalPayloadFiniteComputer.toTM2ComputableInPolyTime

theorem publicPairPhysicalPayload_finitePolytime :
    FairDivision.Optimization.FiniteTM2.FinitePolytime
      offsetHZAnswerPairBits
      (fun y : List ℕ => encode y)
      (HZPublicPairDimensionPrefixRAMExecution.outputWords ∘
        postJob) :=
  ⟨publicPairPhysicalPayloadFiniteComputer⟩

/-- The output retains the answer suffix and includes the exact
physical graph count selected by the source machine. -/
theorem publicPairPhysicalPayload_output
    (words : List Bool × List Bool) :
    (HZPublicPairDimensionPrefixRAMExecution.outputWords ∘
      postJob) words =
      let shape := selectedShape words.1
      shape.1 :: shape.2.1 :: shape.2.2.length ::
        bitWords shape.2.2 ++
          (words.2.length :: bitWords words.2) := by
  rfl

end HZPublicPairDimensionNumericPipelineTM2
end FairDivision.FE.Hardness
