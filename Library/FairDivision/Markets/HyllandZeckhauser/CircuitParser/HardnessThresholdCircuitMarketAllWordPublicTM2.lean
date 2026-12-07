import ArithmeticPrograms.Machines.FiniteTM2Polytime
import FairDivision.Computation.Optimization.Convexity.PolytimeDomainTransport
import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitMarketAllWordTypedTM2
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZBooleanToNumericTM2
import FairDivision.Markets.HyllandZeckhauser.DimensionedAnswer.HardnessHZNumericToBooleanTM2
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZPublicAlphabetCoreCodec
import Algorithms.Complexity.BooleanCircuits.HardnessTM2HeterogeneousComposition

/-!
# Public Boolean tape for the all-word FE market reduction

The concrete numeric circuit-to-market composition is surrounded by
two finite tape converters. The released input and output alphabets are
Boolean. Malformed source words take the empty default through the
fixed graph-length guard.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitMarketAllWordPublicTM2

open Lax759944.BinaryWordEncoding
open LiteralBitEmitterRAM
open CircuitMarketAllWordTypedTM2

variable (s : ThresholdMarketScale)

noncomputable def marketBits
    (bits : List Bool) : List Bool :=
  thresholdGraphWordToOffsetHZMarketWord s
    (match graphOptionJob bits with
      | none => []
      | some j => thresholdGraphBits j.graph)

theorem publicInputToNumeric_finitePolytime :
    FairDivision.Optimization.FiniteTM2.FinitePolytime
      (id : List Bool → List Bool) (fun bits : List Bool => encode (bitWords bits)) id :=
  HZBooleanToNumericTM2.booleanToNumeric_finitePolytime

noncomputable def publicInputToNumericFiniteComputer :
    FairDivision.Optimization.FiniteTM2.FiniteComputer
      (id : List Bool → List Bool) (fun bits : List Bool => encode (bitWords bits)) id :=
  Classical.choice publicInputToNumeric_finitePolytime

noncomputable def publicInputToNumericTM2 :
    Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (fun bits : List Bool => encode (bitWords bits)) id :=
  publicInputToNumericFiniteComputer.toTM2ComputableInPolyTime

theorem numericCircuitMarketAsBits_finitePolytime :
    FairDivision.Optimization.FiniteTM2.FinitePolytime
      (fun bits : List Bool => encode (bitWords bits))
      (fun out : List Bool => encode (bitWords out)) (marketBits s) := by
  exact FairDivision.Optimization.PolytimeDomainTransport.finiteChangeOutput
    (CircuitMarketAllWordTypedTM2.allWordCircuitMarket_finitePolytime s)
    (fun bits => congrArg encode (CircuitMarketAllWordTypedTM2.allWordCircuitMarketTM2_output s bits))

noncomputable def numericCircuitMarketAsBitsFiniteComputer :
    FairDivision.Optimization.FiniteTM2.FiniteComputer
      (fun bits : List Bool => encode (bitWords bits))
      (fun out : List Bool => encode (bitWords out)) (marketBits s) :=
  Classical.choice (numericCircuitMarketAsBits_finitePolytime s)

noncomputable def numericCircuitMarketAsBitsTM2 :
    Turing.TM2ComputableInPolyTime
      (fun bits : List Bool => encode (bitWords bits))
      (fun out : List Bool => encode (bitWords out)) (marketBits s) :=
  (numericCircuitMarketAsBitsFiniteComputer s).toTM2ComputableInPolyTime

theorem publicNumericMarket_finitePolytime :
    FairDivision.Optimization.FiniteTM2.FinitePolytime
      (id : List Bool → List Bool) (fun out : List Bool => encode (bitWords out)) (marketBits s) := by
  simpa [Function.comp_def, id] using
    FairDivision.Optimization.TM2HeterogeneousComposition.finite_comp
      publicInputToNumeric_finitePolytime (numericCircuitMarketAsBits_finitePolytime s)

noncomputable def publicNumericMarketFiniteComputer :
    FairDivision.Optimization.FiniteTM2.FiniteComputer
      (id : List Bool → List Bool) (fun out : List Bool => encode (bitWords out)) (marketBits s) :=
  Classical.choice (publicNumericMarket_finitePolytime s)

noncomputable def publicNumericMarketTM2 :
    Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (fun out : List Bool => encode (bitWords out)) (marketBits s) :=
  (publicNumericMarketFiniteComputer s).toTM2ComputableInPolyTime

/-- All public source words, including malformed words, are handled by
the same finite-alphabet Boolean-to-Boolean market computer. -/
theorem publicBooleanMarket_finitePolytime :
    FairDivision.Optimization.FiniteTM2.FinitePolytime
      (id : List Bool → List Bool) (id : List Bool → List Bool) (marketBits s) := by
  simpa [Function.comp_def, id] using
    FairDivision.Optimization.TM2HeterogeneousComposition.finite_comp
      (publicNumericMarket_finitePolytime s) HZNumericToBooleanTM2.numericToBoolean_finitePolytime

noncomputable def publicBooleanMarketFiniteComputer :
    FairDivision.Optimization.FiniteTM2.FiniteComputer
      (id : List Bool → List Bool) (id : List Bool → List Bool) (marketBits s) :=
  Classical.choice (publicBooleanMarket_finitePolytime s)

noncomputable def publicBooleanMarketTM2 :
    Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) (marketBits s) :=
  (publicBooleanMarketFiniteComputer s).toTM2ComputableInPolyTime

end CircuitMarketAllWordPublicTM2
end FairDivision.FE.Hardness

namespace FairDivision.FE.Hardness
namespace CircuitMarketAllWordPublicTM2

open CircuitMarketAllWordTypedTM2
open CircuitTotalGraphRAMExecution
open MarketTotalGraphOptionInitialRAM
open LiteralBitEmitterRAM

variable (s : ThresholdMarketScale)

/-- Numeric zero/one expansion loses no Boolean graph information. -/
private theorem bitWords_injective :
    Function.Injective bitWords := by
  intro xs ys h
  simpa only [HZPublicAlphabetCodec.decodeBooleanCells_encode_bitWords,
    Option.some.injEq] using congrArg (fun words =>
      HZPublicAlphabetCodec.decodeBooleanCells
        (Lax759944.BinaryWordEncoding.encode words)) h

/-- The option index names the same public graph word that the total
circuit finite machine physically wrote. -/
private theorem option_public_graph_eq_output
    (bits : List Bool) :
    bitWords
      (match graphOptionJob bits with
        | none => []
        | some j => thresholdGraphBits j.graph) =
      totalGraphOutputWords bits := by
  have h := graphOutput_eq_optionInput bits
  cases hj : graphOptionJob bits with
  | none =>
      simpa [hj, inputWords, bitWords] using h.symm
  | some j =>
      simpa [hj, inputWords,
        MarketGuardedGraphTM2.inputWords] using h.symm

/-- On the manuscript's promised source circuit, the released Boolean
machine writes exactly its offset-HZ market instance word. -/
theorem publicBooleanMarketTM2_promised_output
    {n m : ℕ} (C : PureCircuit n m)
    (hC : C.WellFormed)
    (hpositive : 0 < n + m * 4) :
    marketBits s (pureCircuitBits C) =
      pureCircuitWordToOffsetHZMarketWord s
        (pureCircuitBits C) := by
  have hphysical :=
    option_public_graph_eq_output
      (pureCircuitBits C)
  have hcanonical :=
    CircuitTotalGraphTM2.allWordGraphTM2_canonical_output
      C hC
  have hbits :
      (match graphOptionJob
          (pureCircuitBits C) with
        | none => []
        | some j => thresholdGraphBits j.graph) =
      thresholdGraphBits
        (thresholdGraphOfPureCircuit C) := by
    apply bitWords_injective
    exact hphysical.trans hcanonical
  simpa only [marketBits, hbits] using
    CircuitTotalGraphMarketHandoff.promised_source_market_exact s C hC hpositive

/-- A rejected source parse yields the public empty default. -/
theorem publicBooleanMarketTM2_invalid_output
    (bits : List Bool)
    (hbad : decodePureCircuitWord bits = none) :
    marketBits s bits = [] := by
  have hphysical := option_public_graph_eq_output bits
  have hzero :=
    totalGraphOutputWords_invalid bits hbad
  have hbits :
      (match graphOptionJob bits with
        | none => []
        | some j => thresholdGraphBits j.graph) =
      [] := by
    apply bitWords_injective
    simpa [hzero, bitWords] using hphysical
  simpa only [marketBits, hbits] using marketWord_empty s

end CircuitMarketAllWordPublicTM2
end FairDivision.FE.Hardness
