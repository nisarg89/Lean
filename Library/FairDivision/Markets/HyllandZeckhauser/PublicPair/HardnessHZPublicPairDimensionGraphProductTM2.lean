import ArithmeticPrograms.Machines.FiniteTM2Polytime
import ArithmeticPrograms.Machines.LaxFiniteSubstitution
import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZPublicPairDimensionGraphCall
import Lax218471Proofs.Substitution
import Lax218471Proofs.PolynomialBounds
import Mathlib.Tactic

/-!
# One finite TM2 for the paired dimension-prefixed graph and HZ answer

The fixed structured stack program is compiled by the pinned finite
routine compiler. Its one library call is the concrete all-word graph
TM2. The two unique delimiters preserve the source and HZ answer
segments for the final dimension/header stage.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZPublicPairDimensionGraphProductTM2

open Lax759944.BinaryWordEncoding
open LiteralBitEmitterRAM
open Lax218471.Subroutine
open Lax218471.Programs
open Lax218471.PolynomialTime
open Lax218471Proofs.Substitution Lax218471.Substitution
open HZBooleanPairSymbolDelimiter
open HZBooleanPairProductProgram
open HZBooleanPairSentinelProductProgram
open HZBooleanPairSentinelSymbols
open CircuitDimensionGraphRAMExecution
open HZPublicPairDimensionGraphCall
open Polynomial

/-- Source, selected total graph output, and untouched HZ answer. -/
structure GraphAnswerTriple where
  source : List Bool
  graph : List ℕ
  answer : List Bool

/-- The graph field is computed by the existing total graph machine. -/
noncomputable def graphProduct
    (words : List Bool × List Bool) : GraphAnswerTriple :=
  ⟨words.1, totalDimensionGraphOutputWords words.1, words.2⟩

def inputSymbols
    (words : List Bool × List Bool) : List Symbol :=
  encode (bitWords words.1 ++ 2 :: bitWords words.2)

def outputSymbols
    (triple : GraphAnswerTriple) : List Symbol :=
  tripleSymbols triple.source triple.graph triple.answer

/-- The output-length polynomial of the actual first-stage machine,
obtained from the pinned finite-TM push-count theorem. -/
private noncomputable def graphLengthPolynomial : Polynomial ℕ :=
  Classical.choose
    (Lax218471Proofs.OutputBounds.polytime_size
      (⟨CircuitDimensionGraphTM2.allWordDimensionGraphTM2⟩ :
        Polytime
          (fun bits : List Bool => encode (bitWords bits))
          (fun graph : List ℕ => encode graph)
          totalDimensionGraphOutputWords))

private theorem graphLengthPolynomial_spec
    (source : List Bool) :
    (encode (totalDimensionGraphOutputWords source)).length ≤
      graphLengthPolynomial.eval
        (encode (bitWords source)).length := by
  exact (Classical.choose_spec
    (Lax218471Proofs.OutputBounds.polytime_size
      (⟨CircuitDimensionGraphTM2.allWordDimensionGraphTM2⟩ :
        Polytime
          (fun bits : List Bool => encode (bitWords bits))
          (fun graph : List ℕ => encode graph)
          totalDimensionGraphOutputWords))) source

/-- Every visible call argument, call reply, and source-instruction
count is polynomial in the paired finite-alphabet input length. -/
private noncomputable def sizePolynomial : Polynomial ℕ :=
  X + graphLengthPolynomial + 1

private noncomputable def stepsPolynomial : Polynomial ℕ :=
  C 100 * (X + 1) + C 10 * graphLengthPolynomial

private theorem product_program_bounded
    (words : List Bool × List Bool) :
    ∃ n ≤ stepsPolynomial.eval (inputSymbols words).length,
      Executes dimensionGraphCallRelation
        (sizePolynomial.eval (inputSymbols words).length)
        sourceGraphAnswerSentinelProduct
        (ioStore Port.input none (inputSymbols words))
        (ioStore Port.output none
          (outputSymbols (graphProduct words))) n := by
  rcases words with ⟨source, answer⟩
  let a := encode (bitWords source)
  let b := encode (bitWords answer)
  let g := encode (totalDimensionGraphOutputWords source)
  let P := (inputSymbols (source, answer)).length
  have hinput : P = a.length + 3 + b.length := by
    simp [P, inputSymbols, encode_sentinel_pair,
      a, b, List.length_append] <;> omega
  have ha : a.length ≤ P := by omega
  have hb : b.length ≤ P := by omega
  have hgraph := graphLengthPolynomial_spec source
  have hmono := Lax218471Proofs.PolynomialBounds.eval_mono
    graphLengthPolynomial ha
  have hg : g.length ≤ graphLengthPolynomial.eval P :=
    hgraph.trans hmono
  have hsizeSource : a.length ≤ sizePolynomial.eval P := by
    simp [sizePolynomial]
    omega
  have hsizeGraph : g.length ≤ sizePolynomial.eval P := by
    simp [sizePolynomial]
    omega
  have hexec := dimensionGraphProduct_exec
    source answer (sizePolynomial.eval P)
    hsizeSource hsizeGraph
  refine ⟨21 * a.length + 16 * b.length +
    8 * g.length + 38, ?_, ?_⟩
  · simp [stepsPolynomial]
    nlinarith
  · convert hexec using 1 <;>
      simp only [inputSymbols, outputSymbols, graphProduct, ioStore, store] <;>
      (congr 1; funext port; cases port <;> rfl)

/-- The paired finite TM2 computes the graph of the first Boolean word
while returning the second Boolean word untouched. -/
noncomputable def pairedDimensionGraphAnswerFiniteComputer :
    FairDivision.Optimization.FiniteTM2.FiniteComputer
      inputSymbols outputSymbols graphProduct :=
  Classical.choice
    (FairDivision.Optimization.LaxFiniteSubstitution.polytime
      dimensionGraphCallRelation dimensionGraphCallFiniteLibrary
      sourceGraphAnswerSentinelProduct
      Port.input Port.output none
      inputSymbols outputSymbols graphProduct
      stepsPolynomial sizePolynomial
      product_program_bounded)

noncomputable def pairedDimensionGraphAnswerTM2 :
    Turing.TM2ComputableInPolyTime
      inputSymbols outputSymbols graphProduct :=
  pairedDimensionGraphAnswerFiniteComputer.toTM2ComputableInPolyTime

theorem pairedDimensionGraphAnswer_finitePolytime :
    FairDivision.Optimization.FiniteTM2.FinitePolytime
      inputSymbols outputSymbols graphProduct :=
  ⟨pairedDimensionGraphAnswerFiniteComputer⟩

/-- The machine's output has the exact three-segment tape required by
a later dimension/header packer, with the original answer after the
second delimiter. -/
theorem pairedDimensionGraphAnswerTM2_output
    (words : List Bool × List Bool) :
    outputSymbols (graphProduct words) =
      tripleSymbols words.1
        (totalDimensionGraphOutputWords words.1) words.2 :=
  rfl

end HZPublicPairDimensionGraphProductTM2
end FairDivision.FE.Hardness
