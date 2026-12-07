import ArithmeticPrograms.Machines.FiniteTM2Polytime
import ArithmeticPrograms.Machines.LaxFiniteSubstitution
import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZPublicPairDimensionGraphProductTM2
import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZPublicPairGraphProductTM2
import Algorithms.Complexity.BooleanCircuits.HardnessTM2HeterogeneousComposition
import Mathlib.Tactic

/-! Public paired Boolean input through the dimension-prefixed graph
producer. The second word is carried unchanged.  -/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZPublicPairDimensionGraphPipelineTM2

open HZBooleanPairSymbolDelimiter
open Lax759944.BinaryWordEncoding
open HZPublicPairGraphProductTM2
open HZPublicPairDimensionGraphProductTM2
open HZBooleanPairSentinelProductTM2
open HZBooleanPairSentinelSymbols
open CircuitDimensionGraphRAMExecution

/-- The already fixed public pair frame and the dimension-prefixed
graph subroutine have literally matching finite-alphabet tapes. -/
noncomputable def publicPairDimensionGraphFiniteComputer :
    FairDivision.Optimization.FiniteTM2.FiniteComputer
      offsetHZAnswerPairBits
      HZPublicPairDimensionGraphProductTM2.outputSymbols
      HZPublicPairDimensionGraphProductTM2.graphProduct := by
  let h := TM2HeterogeneousComposition.composeFinite
    publicPairSentinelFiniteComputer
    pairedDimensionGraphAnswerFiniteComputer
  simpa [Function.comp_def, id] using h

noncomputable def publicPairDimensionGraphTM2 :
    Turing.TM2ComputableInPolyTime
      offsetHZAnswerPairBits
      HZPublicPairDimensionGraphProductTM2.outputSymbols
      HZPublicPairDimensionGraphProductTM2.graphProduct :=
  publicPairDimensionGraphFiniteComputer.toTM2ComputableInPolyTime

theorem publicPairDimensionGraph_finitePolytime :
    FairDivision.Optimization.FiniteTM2.FinitePolytime
      offsetHZAnswerPairBits
      HZPublicPairDimensionGraphProductTM2.outputSymbols
      HZPublicPairDimensionGraphProductTM2.graphProduct :=
  ⟨publicPairDimensionGraphFiniteComputer⟩

theorem publicPairDimensionGraph_output
    (words : List Bool × List Bool) :
    HZPublicPairDimensionGraphProductTM2.outputSymbols
      (HZPublicPairDimensionGraphProductTM2.graphProduct words) =
      tripleSymbols words.1
        (totalDimensionGraphOutputWords words.1)
        words.2 := rfl

end HZPublicPairDimensionGraphPipelineTM2
end FairDivision.FE.Hardness
