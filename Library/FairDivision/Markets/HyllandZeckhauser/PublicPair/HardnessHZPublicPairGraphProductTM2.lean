import ArithmeticPrograms.Machines.FiniteTM2Polytime
import ArithmeticPrograms.Machines.LaxFiniteSubstitution
import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZBooleanPairSentinelProductTM2
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZBooleanToNumericTM2
import Algorithms.Complexity.BooleanCircuits.HardnessTM2HeterogeneousComposition
import Mathlib.Tactic

/-!
# A single finite machine for public Boolean pair to graph triple

Three concrete finite TM2 stages are joined by the heterogeneous
composition theorem: Boolean-to-numeric tape conversion, the fixed
outer-frame parser and numeric sentinel writer, and the fixed stack
program that calls the total all-word source-to-graph TM2. The second
Boolean word is copied unchanged through the graph computation.

The result contains source, graph, and HZ answer as three exactly
separated finite-alphabet segments. A subsequent fixed packer must
extract dimensions and emit the graph-length and answer-length cells
expected by the all-word HZ decoder.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZPublicPairGraphProductTM2

open Lax759944.BinaryWordEncoding
open HZBooleanToNumericTM2
open HZPublicFrameSentinelRAMExecution
open HZPublicFrameSentinelTM2
open HZBooleanPairSentinelProductTM2
open HZBooleanPairSentinelSymbols HZBooleanPairSymbolDelimiter
open CircuitTotalGraphRAMExecution
open LiteralBitEmitterRAM

/-- Direct public Boolean input to the numeric outer-frame cells.
This is the already concrete Boolean-to-numeric finite TM2, restricted
to the canonical public pair codec. -/
noncomputable def publicPairBooleanToNumericFiniteComputer :
    FairDivision.Optimization.FiniteTM2.FiniteComputer
      offsetHZAnswerPairBits
      (fun words : List Bool × List Bool =>
        encode (inputWords words))
      (id : (List Bool × List Bool) →
        List Bool × List Bool) := by
  let h := HZBooleanToNumericTM2.booleanToNumericFiniteComputer
  refine {
    tm := h.tm
    inputAlphabet := h.inputAlphabet
    outputAlphabet := h.outputAlphabet
    time := h.time
    outputsFun := ?_
    workingAlphabetFinite := h.workingAlphabetFinite }
  intro words
  simpa [inputWords, id] using
    h.outputsFun (offsetHZAnswerPairBits words)

noncomputable def publicPairBooleanToNumericTM2 :
    Turing.TM2ComputableInPolyTime
      offsetHZAnswerPairBits
      (fun words : List Bool × List Bool =>
        encode (inputWords words))
      (id : (List Bool × List Bool) →
        List Bool × List Bool) :=
  publicPairBooleanToNumericFiniteComputer.toTM2ComputableInPolyTime

theorem publicPairBooleanToNumeric_finitePolytime :
    FairDivision.Optimization.FiniteTM2.FinitePolytime
      offsetHZAnswerPairBits
      (fun words : List Bool × List Bool =>
        encode (inputWords words))
      (id : (List Bool × List Bool) →
        List Bool × List Bool) :=
  ⟨publicPairBooleanToNumericFiniteComputer⟩

/-- The sentinel frame packer preserves the abstract pair parameter:
its physical output is the precise numeric encoding used as input to
the graph product. -/
noncomputable def publicPairSentinelPackFiniteComputer :
    FairDivision.Optimization.FiniteTM2.FiniteComputer
      (fun words : List Bool × List Bool =>
        encode (inputWords words))
      inputSymbols
      (id : (List Bool × List Bool) →
        List Bool × List Bool) := by
  let h := HZPublicFrameSentinelTM2.pairedSentinelPackFiniteComputer
  refine {
    tm := h.tm
    inputAlphabet := h.inputAlphabet
    outputAlphabet := h.outputAlphabet
    time := h.time
    outputsFun := ?_
    workingAlphabetFinite := h.workingAlphabetFinite }
  intro words
  simpa [inputSymbols, outputWords,
    id] using h.outputsFun words

noncomputable def publicPairSentinelPackTM2 :
    Turing.TM2ComputableInPolyTime
      (fun words : List Bool × List Bool =>
        encode (inputWords words))
      inputSymbols
      (id : (List Bool × List Bool) →
        List Bool × List Bool) :=
  publicPairSentinelPackFiniteComputer.toTM2ComputableInPolyTime

theorem publicPairSentinelPack_finitePolytime :
    FairDivision.Optimization.FiniteTM2.FinitePolytime
      (fun words : List Bool × List Bool =>
        encode (inputWords words))
      inputSymbols
      (id : (List Bool × List Bool) →
        List Bool × List Bool) :=
  ⟨publicPairSentinelPackFiniteComputer⟩

/-- The exact public pair Boolean stream is converted to the unique
sentinel encoding by two fixed finite machines. -/
noncomputable def publicPairSentinelFiniteComputer :
    FairDivision.Optimization.FiniteTM2.FiniteComputer
      offsetHZAnswerPairBits
      inputSymbols
      (id : (List Bool × List Bool) →
        List Bool × List Bool) := by
  let h := TM2HeterogeneousComposition.composeFinite
    publicPairBooleanToNumericFiniteComputer
    publicPairSentinelPackFiniteComputer
  simpa [Function.comp_def, id] using h

noncomputable def publicPairSentinelTM2 :
    Turing.TM2ComputableInPolyTime
      offsetHZAnswerPairBits
      inputSymbols
      (id : (List Bool × List Bool) →
        List Bool × List Bool) :=
  publicPairSentinelFiniteComputer.toTM2ComputableInPolyTime

theorem publicPairSentinel_finitePolytime :
    FairDivision.Optimization.FiniteTM2.FinitePolytime
      offsetHZAnswerPairBits
      inputSymbols
      (id : (List Bool × List Bool) →
        List Bool × List Bool) :=
  ⟨publicPairSentinelFiniteComputer⟩

/-- The one public finite machine emits the source, selected graph,
and original HZ answer with exact symbol delimiters. It is total on
every pair of Boolean words; source-circuit and HZ-answer correctness
are asserted later only on promised inputs. -/
noncomputable def publicPairGraphProductFiniteComputer :
    FairDivision.Optimization.FiniteTM2.FiniteComputer
      offsetHZAnswerPairBits
      outputSymbols
      graphProduct := by
  let h := TM2HeterogeneousComposition.composeFinite
    publicPairSentinelFiniteComputer
    pairedSentinelSourceGraphAnswerFiniteComputer
  simpa [Function.comp_def, id] using h

noncomputable def publicPairGraphProductTM2 :
    Turing.TM2ComputableInPolyTime
      offsetHZAnswerPairBits
      outputSymbols
      graphProduct :=
  publicPairGraphProductFiniteComputer.toTM2ComputableInPolyTime

theorem publicPairGraphProduct_finitePolytime :
    FairDivision.Optimization.FiniteTM2.FinitePolytime
      offsetHZAnswerPairBits
      outputSymbols
      graphProduct :=
  ⟨publicPairGraphProductFiniteComputer⟩

/-- The output tape retains the complete original answer suffix. -/
theorem publicPairGraphProduct_output
    (words : List Bool × List Bool) :
    outputSymbols (graphProduct words) =
      tripleSymbols words.1
        (totalGraphOutputWords words.1) words.2 :=
  rfl

end HZPublicPairGraphProductTM2
end FairDivision.FE.Hardness
