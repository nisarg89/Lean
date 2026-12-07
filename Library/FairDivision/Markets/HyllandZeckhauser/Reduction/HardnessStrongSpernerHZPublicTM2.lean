import Algorithms.Complexity.BooleanCircuits.HardnessBooleanPairMapperTM2
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerPublicSourceTM2
import Algorithms.Complexity.StrongSperner.Answer.HardnessStrongSpernerPublicAnswerTM2
import FairDivision.Markets.HyllandZeckhauser.Reduction.HardnessStrongSpernerToHZReduction
import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZPublicPairPromisedAnswerTM2
import ArithmeticPrograms.Machines.FiniteTM2Totalization
import Mathlib.Tactic

/-!
# The complete finite public StrongSperner to restricted-HZ reduction

The source machine runs the manuscript's actual restricted-circuit producer
and the released fixed-scale circuit-to-HZ machine. The answer machine retains
the original StrongSperner source while replacing a copy with its restricted
circuit, runs the actual promised-source HZ decoder on the supplied answer,
and passes the recovered assignment with the original source to the actual
first-sign extractor. All public pairs use the existing Boolean pair codec.

The answer's canonical domain includes every Boolean HZ answer for every
positive promised source. A shared polynomial clock extends the composed
finite machine to every Boolean input word. Soundness quantifies every
accepted target answer; no preferred equilibrium or assignment is selected.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace FairDivision.FE.Hardness.StrongSpernerHZPublicTM2

open StrongSpernerUnaryInputCodec
open FairDivision.Optimization.FiniteTM2
open FairDivision.Optimization.PolytimeDomainTransport
open FairDivision.Optimization.TM2HeterogeneousComposition
open FairDivision.Optimization.FiniteTM2Totalization

noncomputable section

/-- Both routines are actual total public Boolean-word functions. -/
def marketSourceBits : List Bool → List Bool :=
  CircuitMarketAllWordPublicTM2.marketBits claimThreeReleaseScale ∘
    StrongSpernerPublicSourceTM2.sourceBits

/-- No private alphabet is erased at the source-machine composition. -/
def sourceComputer : FiniteComputer (id : List Bool → List Bool)
    (id : List Bool → List Bool) marketSourceBits :=
  composeFinite StrongSpernerPublicSourceTM2.computer
    (CircuitMarketAllWordPublicTM2.publicBooleanMarketFiniteComputer claimThreeReleaseScale)

theorem source_finitePolytime :
    FinitePolytime (id : List Bool → List Bool) id marketSourceBits := ⟨sourceComputer⟩

theorem source_on_canonical {N M gates : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) :
    marketSourceBits (strongSpernerCircuitBits C) = strongSpernerToHZMarketWord C hN hM := by
  simp only [marketSourceBits, Function.comp_apply,
    StrongSpernerPublicSourceTM2.sourceBits_on_canonical C hN hM,
    strongSpernerToHZMarketWord]

/-- Arbitrary target answers remain in the canonical runtime domain. -/
structure Job where
  source : StrongSpernerPhysicalSourceTM2.Job
  targetAnswer : List Bool

def publicPair (j : Job) : BooleanPairFrameTM2.Pair :=
  (strongSpernerCircuitBits j.source.circuit, j.targetAnswer)

def inputBits (j : Job) : List Bool := offsetHZAnswerPairBits (publicPair j)

/-- The exact restricted circuit produced from this succinct source. -/
def hzJob (j : Job) : HZPublicPairPromisedAnswerTM2.Job where
  n := (strongSpernerPaperCircuitFin j.source.circuit
    j.source.positive j.source.side).fanoutClosedWireCount
  gates := (strongSpernerPaperCircuitFin j.source.circuit
    j.source.positive j.source.side).fanoutClosedGateCount
  circuit := strongSpernerRestrictedPaperCircuitFin j.source.circuit j.source.positive j.source.side
  wellFormed := strongSpernerRestrictedPaperCircuitFin_wellFormed
    j.source.circuit j.source.positive j.source.side
  answerBits := j.targetAnswer

theorem mapped_pair_eq_hz_pair (j : Job) :
    BooleanPairMapperTM2.mapFirst StrongSpernerPublicSourceTM2.sourceBits (publicPair j) =
      HZPublicPairPromisedAnswerTM2.publicPair (hzJob j) := by
  simp only [BooleanPairMapperTM2.mapFirst, publicPair,
    StrongSpernerPublicSourceTM2.sourceBits_on_canonical
      j.source.circuit j.source.positive j.source.side]
  rfl

/-- The actual decoded assignment word, including the explicit fallback on
unaccepted target answers. It is supplied by the existing physical decoder. -/
def pureReply (j : Job) : List Bool :=
  (CircuitAnswerCanonicalTM2.answerBits ∘ HZDimensionGraphLengthSharpFinalTM2.writerJob)
    (HZPublicPairPromisedAnswerTM2.decoderJob (hzJob j))

/-- Running the source routine on the first paired word retains every supplied
HZ-answer bit, then the promised-source decoder consumes that literal pair. -/
theorem pureReply_finitePolytime :
    FinitePolytime inputBits (id : List Bool → List Bool) pureReply := by
  have hMapped := finiteReindex
    (BooleanPairMapperTM2.mapFirst_public_finitePolytime
      StrongSpernerPublicSourceTM2.sourceBits
      StrongSpernerPublicSourceTM2.sourceBits_finitePolytime) publicPair
  have hMappedJob : FinitePolytime inputBits
      (fun j => offsetHZAnswerPairBits (HZPublicPairPromisedAnswerTM2.publicPair (hzJob j)))
      (id : Job → Job) := by
    apply finiteChangeOutput hMapped
    intro j
    exact congrArg offsetHZAnswerPairBits (mapped_pair_eq_hz_pair j)
  have hDecode := finiteReindex
    HZPublicPairPromisedAnswerTM2.promisedPublicAnswer_finitePolytime hzJob
  exact finiteChangeOutput (finite_comp hMappedJob hDecode) (fun _ => rfl)

/-- First retain the original source around the actual HZ decoder, then invoke
the total physical first-sign answer extractor on that original source. -/
def canonicalAnswer (j : Job) : List Bool :=
  StrongSpernerPublicAnswerTM2.answerBits
    (offsetHZAnswerPairBits ((publicPair j).1, pureReply j))

theorem canonicalAnswer_finitePolytime :
    FinitePolytime inputBits (id : List Bool → List Bool) canonicalAnswer := by
  have hPair := BooleanPairMapperTM2.retainFirst_public_finitePolytime
    publicPair pureReply pureReply_finitePolytime
  have hWord : FinitePolytime inputBits (id : List Bool → List Bool)
      (fun j => offsetHZAnswerPairBits ((publicPair j).1, pureReply j)) :=
    finiteChangeOutput hPair (fun _ => rfl)
  exact finiteChangeOutput
    (finite_comp hWord StrongSpernerPublicAnswerTM2.answerBits_finitePolytime) (fun _ => rfl)

def canonicalAnswerComputer : FiniteComputer inputBits (id : List Bool → List Bool)
    canonicalAnswer := Classical.choice canonicalAnswer_finitePolytime

/-- One actual total finite Boolean answer routine, including malformed input
words. The clock changes no output on the complete canonical typed domain. -/
def answerBits : List Bool → List Bool := total canonicalAnswerComputer

def answerComputer : FiniteComputer (id : List Bool → List Bool)
    (id : List Bool → List Bool) answerBits :=
  Classical.choice (total_finitePolytime canonicalAnswerComputer)

theorem answer_finitePolytime :
    FinitePolytime (id : List Bool → List Bool) id answerBits := ⟨answerComputer⟩

theorem answer_on_canonical (j : Job) : answerBits (inputBits j) = canonicalAnswer j :=
  total_agreement canonicalAnswerComputer j

/-- The positive restricted source has the exact dimensions expected by the
existing HZ decoder, including the fanout closure and its sink gates. -/
theorem hzJob_positive (j : Job) : 0 < (hzJob j).n + (hzJob j).gates * 4 := by
  dsimp [hzJob]
  unfold PureCircuit.fanoutClosedWireCount
  omega

/-- Every accepted answer is decoded to a satisfying assignment of the same
restricted circuit used by the physical first-sign extractor. -/
theorem pureReply_sound (j : Job)
    (hAccepted : restrictedHZThreeValueWordRelation
      claimThreeReleaseScale.claimThreeTargetError
      (marketSourceBits (strongSpernerCircuitBits j.source.circuit)) j.targetAnswer) :
    (strongSpernerRestrictedPaperCircuitFin
      j.source.circuit j.source.positive j.source.side).IsSolutionWord (pureReply j) := by
  have hPair := mapped_pair_eq_hz_pair j
  have hSource := source_on_canonical j.source.circuit j.source.positive j.source.side
  have hTransform := strongSpernerToHZMarketWord_eq_transform
    j.source.circuit j.source.positive j.source.side
  have hRestricted : strongSpernerRestrictedPaperSourceBits
      j.source.circuit j.source.positive j.source.side =
      pureCircuitBits (hzJob j).circuit := by
    rfl
  have hTarget : restrictedHZThreeValueWordRelation
      claimThreeReleaseScale.claimThreeTargetError
      (pureCircuitWordToOffsetHZMarketWord claimThreeReleaseScale
        (pureCircuitBits (hzJob j).circuit)) (hzJob j).answerBits := by
    simpa only [hSource, hTransform, hRestricted, hzJob] using hAccepted
  exact HZPublicPairPromisedAnswerTM2.promisedPublicAnswer_sound
    (hzJob j) (hzJob_positive j) hTarget

/-- The same finite all-word answer computer is sound for every accepted HZ
answer word, without a selected target equilibrium or assignment witness. -/
theorem every_target_answer_sound {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) (hN : 0 < N) (hM : 2 ≤ M)
    (targetAnswer : List Bool)
    (hAccepted : restrictedHZThreeValueWordRelation
      claimThreeReleaseScale.claimThreeTargetError
      (marketSourceBits (strongSpernerCircuitBits C)) targetAnswer) :
    (C.promisedLabel hM).IsTwoSignAnswerWord
      (answerBits (offsetHZAnswerPairBits (strongSpernerCircuitBits C, targetAnswer))) := by
  let source : StrongSpernerPhysicalSourceTM2.Job := ⟨N, M, gates, C, hN, hM⟩
  let j : Job := ⟨source, targetAnswer⟩
  have hPure := pureReply_sound j hAccepted
  obtain ⟨value, hWord, hValue⟩ := hPure
  let answerJob : StrongSpernerAnswerTM2.Job := ⟨source, value, hValue⟩
  have hPair : StrongSpernerPublicAnswerTM2.publicPair answerJob =
      ((publicPair j).1, pureReply j) := by
    apply Prod.ext
    · rfl
    · exact hWord.symm
  have hSound := StrongSpernerPublicAnswerTM2.answerBits_on_valid_sound answerJob
  rw [hPair] at hSound
  have hCanonical : (C.promisedLabel hM).IsTwoSignAnswerWord (canonicalAnswer j) := hSound
  have hAnswer := answer_on_canonical j
  rw [← hAnswer] at hCanonical
  simpa only [inputBits, publicPair, j, source] using hCanonical

/-- The released source word satisfies precisely the manuscript's three-value
rational HZ promise on every positive succinct StrongSperner source. -/
theorem source_promise {N M gates : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) :
    let D := strongSpernerRestrictedPaperCircuit C hN hM
    let G := thresholdGraphOfPureCircuit D
    ∃ u : Fin (claimThreeReleaseScale.marketSize G) →
        Fin (claimThreeReleaseScale.marketSize G) → ℚ,
      marketSourceBits (strongSpernerCircuitBits C) = FairDivision.FE.rationalInstanceBits u ∧
      RestrictedHZThreeValuePromise u := by
  rw [source_on_canonical C hN hM]
  exact strongSpernerToHZMarketWord_source_promise C hN hM

end

end FairDivision.FE.Hardness.StrongSpernerHZPublicTM2
