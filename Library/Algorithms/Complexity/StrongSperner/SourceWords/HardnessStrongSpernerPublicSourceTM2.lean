import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPhysicalSourceTM2
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZBooleanToNumericTM2
import FairDivision.Markets.HyllandZeckhauser.DimensionedAnswer.HardnessHZNumericToBooleanTM2
import ArithmeticPrograms.Machines.FiniteTM2Totalization
import ArithmeticPrograms.Machines.TM2HeterogeneousComposition

/-!
# Total public Boolean machine for the manuscript StrongSperner source

The exact initialized canonical source computer is surrounded by the
existing finite Boolean/numeric tape converters. The shared polynomial
clock then produces one total Boolean word function, including malformed
source words, while preserving the exact manuscript circuit word on
every canonical positive StrongSperner input.

 This is the source-to-restricted-
Pure-Circuit machine; it does not assert End-of-Line hardness of the
StrongSperner source relation.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerPublicSourceTM2

open StrongSpernerPhysicalSourceTM2
open StrongSpernerUnaryInputCodec
open LiteralBitEmitterRAM
open FairDivision.Optimization.FiniteTM2
open FairDivision.Optimization.TM2HeterogeneousComposition
open FairDivision.Optimization.FiniteTM2Totalization

noncomputable section


def inputBits (j : Job) : List Bool := strongSpernerCircuitBits j.circuit

def outputBits (j : Job) : List Bool :=
  strongSpernerRestrictedPaperSourceBits j.circuit j.positive j.side

/-- The literal public-to-numeric converter, indexed by the same
mathematical source instance as the initialized RAM computer. -/
def inputComputer : FiniteComputer inputBits inputEncoding (id : Job → Job) where
  toTM2ComputableInPolyTime := {
    tm := HZBooleanToNumericTM2.booleanToNumericTM2.tm
    inputAlphabet := HZBooleanToNumericTM2.booleanToNumericTM2.inputAlphabet
    outputAlphabet := HZBooleanToNumericTM2.booleanToNumericTM2.outputAlphabet
    time := HZBooleanToNumericTM2.booleanToNumericTM2.time
    outputsFun := fun j => by
      simpa [inputBits, inputEncoding, inputWords] using
        HZBooleanToNumericTM2.booleanToNumericTM2.outputsFun (inputBits j) }
  workingAlphabetFinite := by
    intro k
    change Fintype (HZBooleanToNumericTM2.Alphabet k)
    cases k <;> infer_instance

/-- The literal numeric-to-public converter, applied to the produced
restricted circuit word. -/
def outputComputer : FiniteComputer outputEncoding outputBits (id : Job → Job) where
  toTM2ComputableInPolyTime := {
    tm := HZNumericToBooleanTM2.numericToBooleanTM2.tm
    inputAlphabet := HZNumericToBooleanTM2.numericToBooleanTM2.inputAlphabet
    outputAlphabet := HZNumericToBooleanTM2.numericToBooleanTM2.outputAlphabet
    time := HZNumericToBooleanTM2.numericToBooleanTM2.time
    outputsFun := fun j => by
      simpa [outputBits, outputEncoding, outputWords] using
        HZNumericToBooleanTM2.numericToBooleanTM2.outputsFun (outputBits j) }
  workingAlphabetFinite := by
    intro k
    change Fintype (HZNumericToBooleanTM2.Alphabet k)
    cases k <;> infer_instance

/-- One actual finite canonical Boolean computer, preserving the
finite alphabets of the two literal converters and the source machine. -/
def canonicalComputer : FiniteComputer inputBits outputBits (id : Job → Job) := by
  let source := Classical.choice StrongSpernerPhysicalSourceTM2.finitePolytime
  let first := composeFinite inputComputer source
  let both := composeFinite first outputComputer
  simpa [Function.comp_def, id] using both

/-- The public source transformer has a defined result and a polynomial
finite machine on every Boolean word, including every malformed word. -/
def sourceBits : List Bool → List Bool := total canonicalComputer


theorem sourceBits_finitePolytime : FinitePolytime
    (id : List Bool → List Bool) (id : List Bool → List Bool) sourceBits :=
  total_finitePolytime canonicalComputer

/-- Canonical source words produce exactly the paper's explicit
restricted circuit word, independent of the clock's fallback behavior. -/
theorem sourceBits_on_canonical
    {N M gates : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) :
    sourceBits (strongSpernerCircuitBits C) =
      strongSpernerRestrictedPaperSourceBits C hN hM := by
  let j : Job := ⟨N, M, gates, C, hN, hM⟩
  exact total_agreement canonicalComputer j

/-- Every promised source word is sent to the exact restricted
Pure-Circuit language used by the manuscript market reduction. -/
theorem sourceBits_on_canonical_restricted
    {N M gates : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) :
    IsRestrictedPureCircuitWord (sourceBits (strongSpernerCircuitBits C)) := by
  rw [sourceBits_on_canonical C hN hM]
  exact strongSpernerRestrictedPaperSourceBits_restricted C hN hM

/-- A public Boolean TM2 witness, with every private alphabet finite. -/
def computer : FiniteComputer (id : List Bool → List Bool)
    (id : List Bool → List Bool) sourceBits :=
  Classical.choice sourceBits_finitePolytime

end

end StrongSpernerPublicSourceTM2
end FairDivision.FE.Hardness
