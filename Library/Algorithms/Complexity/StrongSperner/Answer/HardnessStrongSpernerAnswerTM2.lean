import Algorithms.Complexity.StrongSperner.Answer.HardnessStrongSpernerAnswerResources
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessIMPWordBoundMonotone
import ArithmeticPrograms.RAM.FiniteRamToTM
import ArithmeticPrograms.Machines.FiniteTM2Totalization
import Lax109476Proofs.RamAutomaticLayout
import Lax109476Proofs.RamTransfer
import Mathlib.Tactic

/-!
# Finite polynomial machine for initialized StrongSperner answer extraction

One native RAM program parses the framed source and assignment, computes
all source address scalars, fills every answer bank, and writes the exact
manuscript 2N witness word. The finite RAM simulator gives a canonical
finite TM2 computer; the shared clock supplies a total word extension
which agrees on every valid source/assignment pair.

-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace FairDivision.FE.Hardness
namespace StrongSpernerAnswerTM2

open Polynomial
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning Lax808846Proofs.Compile
open Lax759944.BinaryWordEncoding Lax759944.RamPolytime
open LiteralBitEmitterRAM
open StrongSpernerUnaryInputCodec
open StrongSpernerInitialAnswerRAM
open StrongSpernerAnswerResources
open StrongSpernerPhysicalSourceWordBounds
open FairDivision.Optimization.FiniteTM2

/-- The typed domain contains every satisfying assignment of every
canonical positive source circuit, so soundness is for every target
answer and does not select a preferred assignment. -/
structure Job where
  source : StrongSpernerPhysicalSourceTM2.Job
  value : Fin (strongSpernerPaperCircuitFin source.circuit source.positive source.side).fanoutClosedWireCount →
    PureValue
  solution :
    (strongSpernerPaperCircuitFin source.circuit source.positive source.side).closedCircuit.IsSolution value


def raw (j : Job) : List ℕ := inputWords j.source.circuit j.source.positive j.source.side j.value

def output (j : Job) : List ℕ := bitWords
  (j.source.circuit.restrictedPaperFirstSignWordFin j.source.positive j.source.side j.value)

def inputEncoding (j : Job) : List Symbol := encode (raw j)
def outputEncoding (j : Job) : List Symbol := encode (output j)

def layout : Layout := Lax109476Proofs.RamAutomaticLayout.layout initializeAnswer

def program : Lax808846.Ram.Program := compileProgram layout initializeAnswer

theorem layout_ok : Com.Ok layout initializeAnswer :=
  Lax109476Proofs.RamAutomaticLayout.layout_ok initializeAnswer


noncomputable def wordPolynomial : Polynomial ℕ := StrongSpernerPhysicalSourceTM2.valuePolynomial +
  C (Lax109476Proofs.RamTransfer.layoutAllowance layout + 1)

noncomputable def timePolynomial : Polynomial ℕ := C (layout.const * 1000000) *
  StrongSpernerPhysicalSourceTM2.sizePolynomial ^ 4 + 1


def valueBound (j : Job) : ℕ := sourceWordBound (strongSpernerCircuitBits j.source.circuit).length

theorem sourceLength_le_raw (j : Job) :
    (strongSpernerCircuitBits j.source.circuit).length ≤ (raw j).length := by
  simp [raw, inputWords, bitWords] <;> omega

/-- Every framed logical-input cell is at most its total logical length. -/
theorem input_entry_le_length (j : Job) (z : ℕ) (hz : z ∈ (raw j).length :: raw j) :
    z ≤ (raw j).length := by
  have hLen : (raw j).length = (strongSpernerCircuitBits j.source.circuit).length +
      (pureAssignmentBits _ j.value).length + 2 := by
    simp [raw, inputWords, bitWords]
    omega
  rcases List.mem_cons.mp hz with rfl | hz
  · exact le_rfl
  · simp only [raw, inputWords, List.mem_cons, List.mem_append] at hz
    rcases hz with rfl | hz | rfl | hz
    · omega
    · have hh := StrongSpernerPhysicalSourceTM2.bitWords_entry hz; omega
    · omega
    · have hh := StrongSpernerPhysicalSourceTM2.bitWords_entry hz; omega


theorem raw_length_lt_valueBound (j : Job) : (raw j).length < valueBound j := by
  let P := sourceSizeEnvelope (strongSpernerCircuitBits j.source.circuit).length
  have h := sizeBounds j.source.circuit j.source.positive j.source.side
  have hL : (strongSpernerCircuitBits j.source.circuit).length + 2 ≤ P := h.length
  have hP : 100 ≤ P := h.hundred
  have hn :
      (strongSpernerPaperCircuitFin j.source.circuit j.source.positive j.source.side).fanoutClosedWireCount ≤
        8 * P + 2 :=
    closedWires_le_envelope j.source.circuit j.source.positive j.source.side
  have hLen : (raw j).length = (strongSpernerCircuitBits j.source.circuit).length +
      2 * (strongSpernerPaperCircuitFin j.source.circuit j.source.positive j.source.side).fanoutClosedWireCount +
      2 := by
    simp [raw, inputWords, bitWords, assignmentBits_length] <;> omega
  have hPositive : 0 < P := by omega
  have hP3 : P ≤ P ^ 3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hPositive (by decide : 1 ≤ 3)
  change _ < 100000 * P ^ 3 + 1
  omega

/-- The actual zero-memory answer command has its exact deterministic
output on every valid source/assignment pair. -/
theorem initial_run (j : Job) :
    ∃ τ, Run (valueBound j) initializeAnswer
        (initEnv (answerArrayCapacity j.source.circuit j.source.positive j.source.side)
          ((raw j).length :: raw j)) τ
        (initializedAnswerCost j.source.circuit j.source.positive j.source.side) ∧
      τ.out = output j := by
  rcases answer_word_bounds j.source.circuit j.source.positive j.source.side with
    ⟨hScalar, hWord, hBinary, hWitness, hAnswer, hCorrected, hBudget⟩
  obtain ⟨τ, hr, hout, _⟩ := initializeAnswer_run j.source.circuit j.source.positive j.source.side
    j.value j.solution hScalar hWord hBinary hWitness hAnswer hCorrected hBudget
  exact ⟨τ, hr, hout⟩

/-- One native compiled program works at every sufficiently large word
width, with the exact physical input framing and zero initial memory. -/
theorem runsTo_atWidth (j : Job) (w : ℕ)
    (hw : Nat.size (valueBound j) + Lax109476Proofs.RamTransfer.layoutAllowance layout ≤ w) :
    ∃ t ≤ layout.const * initializedAnswerCost j.source.circuit j.source.positive j.source.side + 1,
      Lax808846.Ram.RunsTo w program ((raw j).length :: raw j) (output j) t := by
  let B := valueBound j
  let v := Nat.size B
  have hB : 2 < B := StrongSpernerPhysicalSourceTM2.sourceWordBound_positive _
  have hpow : B < 2 ^ v := Nat.lt_size_self B
  have hv : 0 < v := by
    by_contra hzero
    have hv0 : v = 0 := by omega
    rw [hv0] at hpow
    norm_num at hpow
    omega
  have hFit : layout.FitsWords (2 ^ v) w :=
    Lax109476Proofs.RamTransfer.layout_fits hv hw
  obtain ⟨τ, hr, hout⟩ := initial_run j
  have hr' := IMPWordBoundMonotone.Run.monoBound hpow.le hr
  obtain ⟨k, hk, hBig⟩ := hr'
  obtain ⟨t, ht, hMachine⟩ :=
    Lax808846Proofs.Simulation.compileProgram_runsTo hFit layout_ok
      (fun z hz => ((input_entry_le_length j z hz).trans_lt
        (raw_length_lt_valueBound j)).trans_le hpow.le) hBig
  refine ⟨t, ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hk) 1), ?_⟩
  simpa [program, hout] using hMachine


theorem required_width_le_polynomial (j : Job) :
    Nat.size (valueBound j) + Lax109476Proofs.RamTransfer.layoutAllowance layout ≤
      wordPolynomial.eval (bitSize (raw j)) := by
  have hsize := Lax109476Proofs.RationalSizeBounds.size_le_self (valueBound j)
  have hL : (strongSpernerCircuitBits j.source.circuit).length ≤ bitSize (raw j) :=
    (sourceLength_le_raw j).trans (Lax759944Proofs.Encoding.length_le_bitSize (raw j))
  have hB : valueBound j ≤ sourceWordBound (bitSize (raw j)) :=
    StrongSpernerPhysicalSourceTM2.sourceWordBound_mono hL
  simp only [wordPolynomial, eval_add, eval_C, StrongSpernerPhysicalSourceTM2.valuePolynomial_eval]
  omega


theorem time_le_polynomial (j : Job) :
    layout.const * initializedAnswerCost j.source.circuit j.source.positive j.source.side + 1 ≤
      timePolynomial.eval (bitSize (raw j)) := by
  have hTime := initializedAnswerCost_le_envelope j.source.circuit j.source.positive j.source.side
  have hL : (strongSpernerCircuitBits j.source.circuit).length ≤ bitSize (raw j) :=
    (sourceLength_le_raw j).trans (Lax759944Proofs.Encoding.length_le_bitSize (raw j))
  have hP := StrongSpernerPhysicalSourceTM2.sourceSizeEnvelope_mono hL
  have hCost : initializedAnswerCost j.source.circuit j.source.positive j.source.side ≤
      1000000 * (sourceSizeEnvelope (bitSize (raw j))) ^ 4 :=
    hTime.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP 4))
  simpa [timePolynomial, StrongSpernerPhysicalSourceTM2.sizePolynomial_eval,
    eval_add, eval_mul, eval_pow, eval_C, Nat.mul_assoc] using
    Nat.add_le_add_right (Nat.mul_le_mul_left layout.const hCost) 1


theorem words_fit (j : Job) : FitsInWords (wordPolynomial.eval (bitSize (raw j)))
    (((raw j).length :: raw j) ++ output j) := by
  let W := wordPolynomial.eval (bitSize (raw j))
  have hL : (strongSpernerCircuitBits j.source.circuit).length ≤ bitSize (raw j) :=
    (sourceLength_le_raw j).trans (Lax759944Proofs.Encoding.length_le_bitSize (raw j))
  have hB : valueBound j ≤ W := by
    have hh := StrongSpernerPhysicalSourceTM2.sourceWordBound_mono hL
    simp only [W, wordPolynomial, eval_add, eval_C,
      StrongSpernerPhysicalSourceTM2.valuePolynomial_eval]
    exact hh.trans (Nat.le_add_right _ _)
  have hPositive : 2 < valueBound j := StrongSpernerPhysicalSourceTM2.sourceWordBound_positive _
  intro z hz
  have hzW : z ≤ W := by
    rcases List.mem_append.mp hz with hz | hz
    · have hh := (input_entry_le_length j z hz).trans_lt (raw_length_lt_valueBound j)
      omega
    · have hh := StrongSpernerPhysicalSourceTM2.bitWords_entry (show z ∈ bitWords _ from hz)
      omega
  exact hzW.trans_lt (Nat.lt_two_pow_self (n := W))

/-- A complete finite canonical answer computer, with all runtime
premises proved from the public word dimensions. -/
theorem finitePolytime : FinitePolytime inputEncoding outputEncoding (id : Job → Job) := by
  apply FairDivision.Optimization.FiniteRamToTM.of_uniform_current_runs
    raw output id program wordPolynomial timePolynomial
  intro j
  refine ⟨words_fit j, ?_⟩
  intro w hw
  obtain ⟨t, ht, hr⟩ := runsTo_atWidth j w ((required_width_le_polynomial j).trans hw)
  exact ⟨t, ht.trans (time_le_polynomial j), hr⟩

noncomputable section

/-- A total finite-word answer function, agreeing with the exact
manuscript extractor on every valid encoded source/assignment pair. -/
def totalAnswer : List Symbol → List Symbol :=
  FairDivision.Optimization.FiniteTM2Totalization.total (Classical.choice finitePolytime)


theorem totalAnswer_finitePolytime : FinitePolytime
    (id : List Symbol → List Symbol) (id : List Symbol → List Symbol) totalAnswer :=
  FairDivision.Optimization.FiniteTM2Totalization.total_finitePolytime _


theorem totalAnswer_on_valid (j : Job) : totalAnswer (inputEncoding j) = outputEncoding j :=
  FairDivision.Optimization.FiniteTM2Totalization.total_agreement _ j

end

end StrongSpernerAnswerTM2
end FairDivision.FE.Hardness
