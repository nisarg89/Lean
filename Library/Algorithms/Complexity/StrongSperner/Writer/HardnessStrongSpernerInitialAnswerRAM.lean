import Algorithms.Complexity.StrongSperner.Answer.HardnessStrongSpernerAnswerScalarSetupRAM
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerInitialSourceRAM
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPhysicalSourceWordBounds
import ArithmeticPrograms.RAM.RamInputSuffix
import Mathlib.Tactic

/-!
# Initialized physical StrongSperner answer extraction

The logical tape has a length-framed public source word followed by
a length-framed three-valued assignment word. The ordinary physical
RAM prefix is read first. Source dimensions and all scalar values are
parsed or computed; every assignment, purity, and sign-hit bank starts
at zero and is filled by the fixed command. The final output is the
exact deterministic manuscript answer word.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerInitialAnswerRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open StrongSpernerUnaryInputCodec
open StrongSpernerRawSourceRAM
open StrongSpernerRawGateArraysRAM
open StrongSpernerRawOutputRAM
open StrongSpernerRawDescriptorFinish
open StrongSpernerPhysicalArrayCapacities
open StrongSpernerInitialSourceRAM
open StrongSpernerAnswerCoreRAM
open StrongSpernerAnswerScalarSetupRAM
open StrongSpernerPhysicalSourceWordBounds
open StrongSpernerPhysicalScalarRootReadyRAM
open StrongSpernerRootMapWordBounds
open FairDivision.Optimization.RamInputSuffix
open FairDivision.FE.RAMArrayLengthPreservation


def answerArrayCapacity {N M gates : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) (name : String) : ℕ :=
  if name = "answer.assignment" then (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount
  else if name = "answer.goodCopies" ∨ name = "sign.hits" then paperCopyCount N M
  else physicalArrayCapacity C (paperPurifyGates N M) name

/-- Both component lengths are actual public tape words. -/
def inputWords {N M gates : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount → PureValue) :
    List ℕ :=
  (strongSpernerCircuitBits C).length ::
    (bitWords (strongSpernerCircuitBits C) ++
      (pureAssignmentBits _ value).length :: bitWords (pureAssignmentBits _ value))

/-- The source parser is reused verbatim after the inner source frame
has been read. Its unread suffix is preserved by the generic RAM
input-suffix theorem. -/
def initializeAnswer : Com :=
  .seq (.read "input.totalLength")
    (.seq (.read "input.remaining")
      (.seq (.assign "input.valid" (.lit 1))
        (.seq readStrongSpernerRawSource
          (.seq (.read "answer.bitLength") (.seq setupAnswerScalars produceAnswer)))))


def initializedAnswerCost {N M gates : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) : ℕ :=
  initialSourceReadCost C + 2 + answerScalarSetupCost M +
    answerCoreCost N M (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount

theorem assignmentBits_length {n : ℕ} (value : Fin n → PureValue) :
    (pureAssignmentBits n value).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      cases h : value 0 <;> simp [pureAssignmentBits, pureValueBits, h, ih] <;> omega

/-- A single initialized command reads the complete public source
and target assignment and emits the exact manuscript answer. -/
theorem initializeAnswer_run
    {N M gates B : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount → PureValue)
    (hValue : (strongSpernerRestrictedPaperCircuitFin C hN hM).IsSolution value)
    (hScalar : ScalarPreparationWordBounds C B)
    (hWord : (strongSpernerCircuitBits C).length + 2 < B)
    (hBinaryInputs : N * Nat.size M < B)
    (hWitness : N + N < B)
    (hAnswer : 2 * (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount < B)
    (hCorrected : C.correctedUnaryGates < B)
    (hBudget : rootMapWordBudget N M (paperPurifyGates N M) < B) :
    let x := inputWords C hN hM value
    ∃ τ, Run B initializeAnswer
        (initEnv (answerArrayCapacity C hN hM) (x.length :: x)) τ
        (initializedAnswerCost C hN hM) ∧
      τ.out = bitWords (C.restrictedPaperFirstSignWordFin hN hM value) ∧ τ.inp = [] := by
  dsimp
  let x := inputWords C hN hM value
  let source := bitWords (strongSpernerCircuitBits C)
  let sourceLength := (strongSpernerCircuitBits C).length
  let answer := bitWords (pureAssignmentBits _ value)
  let answerLength := (pureAssignmentBits _ value).length
  let suffix := answerLength :: answer
  let σ := initEnv (answerArrayCapacity C hN hM) (x.length :: x)
  let σ₁ : Env := { σ.setVar "input.totalLength" x.length with inp := x }
  have rOuter : Run B (.read "input.totalLength") σ σ₁ 1 := by
    exact Run.read rfl
  let σ₂ : Env := { σ₁.setVar "input.remaining" sourceLength with inp := source ++ suffix }
  have rLength : Run B (.read "input.remaining") σ₁ σ₂ 1 := by
    apply Run.read
    rfl
  let σ₃ := σ₂.setVar "input.valid" 1
  have rValid : Run B (.assign "input.valid" (.lit 1)) σ₂ σ₃ 2 := by
    simpa [σ₃, Expr.size] using Run.assign
      (evalB_lit (by have hh := hScalar.wordThirteen; omega : 1 < B))
  let base : Env := { σ₃ with inp := source }
  have hRawInitial := initial_raw_prefixes C (paperPurifyGates N M) []
  have hRaw : RawGatePrefixes C 0 base := by
    simpa [RawGatePrefixes, base, σ₃, σ₂, σ₁, σ, initEnv, answerArrayCapacity]
      using hRawInitial.1
  have hOutputs : RawOutputPrefix C 0 base := by
    simpa [RawOutputPrefix, base, σ₃, σ₂, σ₁, σ, initEnv, answerArrayCapacity]
      using hRawInitial.2
  have hDimensions := dimensions_le_word_length C
  have hBounded : base.InpBounded B := by
    intro z hz
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hz
    cases b <;> simp [bitWord] <;> have hh := hScalar.wordThirteen <;> omega
  obtain ⟨τSource, rSource, _, hNSource, hMSource, hGSource, hInputSource,
      _, _, _, hOutputSource⟩ :=
    (readStrongSpernerRawSource_spec C
      (by have hh := hScalar.wordThirteen; omega)
      (by omega) (by omega) (by omega) hBinaryInputs
      (by simpa [bitWords] using (show sourceLength < B by omega))) base
      ⟨hRaw, hOutputs, rfl, by simp [base, σ₃, σ₂, σ₁, source, sourceLength, bitWords],
        by simp [base, σ₃], hBounded⟩
  let υ := appendInput τSource suffix
  have rSourceSuffix : Run B readStrongSpernerRawSource σ₃ υ
      (initialSourceReadCost C - 3) := by
    have hr := run_appendInput rSource suffix
    have hStart : appendInput base suffix = σ₃ := rfl
    rw [hStart] at hr
    simpa [υ, initialSourceReadCost] using hr
  have hInputυ : υ.inp = answerLength :: answer := by
    simp [υ, appendInput, hInputSource, suffix]
  let θ : Env := { υ.setVar "answer.bitLength" answerLength with inp := answer }
  have rAnswerLength : Run B (.read "answer.bitLength") υ θ 1 := Run.read hInputυ
  have hAnswerLength : answerLength = 2 *
      (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount := assignmentBits_length value
  obtain ⟨κ, rScalars, hScalars, hArraysκ, hInputκ, hOutputκ⟩ :=
    (setupAnswerScalars_spec C hN hM hScalar hWitness hAnswer) θ
      ⟨by simpa [θ, υ, appendInput] using hNSource,
        by simpa [θ, υ, appendInput] using hMSource,
        by simpa [θ, υ, appendInput] using hGSource,
        by simp [θ, hAnswerLength]⟩
  have rPrefix : Run B
      (.seq (.read "input.totalLength")
        (.seq (.read "input.remaining")
          (.seq (.assign "input.valid" (.lit 1))
            (.seq readStrongSpernerRawSource
              (.seq (.read "answer.bitLength") setupAnswerScalars))))) σ κ
      (initialSourceReadCost C + 2 + answerScalarSetupCost M) := by
    have hr := rOuter.seq (rLength.seq (rValid.seq
      (rSourceSuffix.seq (rAnswerLength.seq rScalars))))
    have hCost : 3 ≤ initialSourceReadCost C := by dsimp [initialSourceReadCost]; omega
    convert hr using 1 <;> omega
  have hLengths : AnswerBankLengths C hN hM κ := by
    refine ⟨?_, ?_, ?_⟩
    · rw [run_array_length rPrefix]
      simp [σ, initEnv, answerArrayCapacity]
    · rw [run_array_length rPrefix]
      simp [σ, initEnv, answerArrayCapacity]
    · rw [run_array_length rPrefix]
      simp [σ, initEnv, answerArrayCapacity]
  have hInputCore : κ.inp = bitWords (pureAssignmentBits _ value) ++ [] := by
    simpa [θ, answer] using hInputκ
  have hWires : (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount < B := by omega
  have hRawWires : C.labelStageWires (paperPurifyGates N M) +
      (N * paperSorterSteps (paperPurifyGates N M + 1)) * 5 < B := by
    simpa [paperPurifyGates_add_one N M hN hM] using hScalar.finalWires
  obtain ⟨τ, rCore, hOutputτ, hInputτ⟩ :=
    (produceAnswer_spec C hN hM value hValue [] hScalar.wordThirteen
      hScalar.copies hWitness hCorrected hRawWires hWires hBudget) κ
      ⟨hScalars, hLengths, hInputCore⟩
  refine ⟨τ, ?_, ?_, hInputτ⟩
  · have hr := rOuter.seq (rLength.seq (rValid.seq
        (rSourceSuffix.seq (rAnswerLength.seq (rScalars.seq rCore)))))
    have hCost : 3 ≤ initialSourceReadCost C := by dsimp [initialSourceReadCost]; omega
    have hr' : Run B initializeAnswer σ τ
        (1 + (1 + (2 + ((initialSourceReadCost C - 3) +
          (1 + (answerScalarSetupCost M +
            answerCoreCost N M (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount)))))) := by
      simpa [initializeAnswer] using hr
    exact hr'.mono (by dsimp [initializedAnswerCost]; omega)
  · have hEmpty : κ.out = [] := by
      rw [hOutputκ]
      simp [θ, υ, appendInput, hOutputSource, base, σ₃, σ₂, σ₁, σ, initEnv]
    simpa [hEmpty] using hOutputτ

end StrongSpernerInitialAnswerRAM
end FairDivision.FE.Hardness
