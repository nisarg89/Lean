import ArithmeticPrograms.RAM.FiniteRamToTM
import FairDivision.Computation.Optimization.Convexity.PolytimeDomainTransport
import FairDivision.Markets.HyllandZeckhauser.CircuitAnswer.HardnessThresholdCircuitAnswerUniformRAMExecution
import Lax759944Proofs.RamToTM.Polytime
import Lax759944Proofs.Encoding

/-!
# A finite TM2 for canonical FE threshold-answer jobs

This module constructs the actual finite Turing machine obtained by lowering
one fixed physical answer-decoder program through the pinned current-RAM
simulation. Its domain is the typed canonical source-circuit and
Boolean threshold-answer pair. The arbitrary numeric-tape and public Boolean
framing theorems are separate obligations. No polynomial-time premise is
assumed in the theorem below.


-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace FairDivision.FE.Hardness
namespace CircuitAnswerCanonicalTM2

open Lax759944.BinaryWordEncoding
open Lax759944Proofs.Legacy.RamPolytime
open Lax759944Proofs.RamToTM
open Lax808846Proofs.Compile
open LiteralBitEmitterRAM
open CircuitAnswerUniformRAMExecution
open CircuitAnswerWordBound
open Polynomial
open Turing TM2

private def answerProgram : Lax808846.Ram.Program :=
  compileProgram uniformAnswerLayout
    CircuitAnswerUniformGuardRAM.guardedUniformCircuitAnswerCore

/-- A single polynomial word budget. Its constant accounts for the
fixed compiler layout; the linear term covers the rational parser and
metadata widths. -/
noncomputable def answerWordPolynomial : Polynomial ℕ :=
  C 4 * X +
    C (Lax109476Proofs.RamTransfer.layoutAllowance
      uniformAnswerLayout + 64)

/-- A single polynomial budget for the legacy RAM after the native-input
lowerer. The constants depend only on the fixed compiled program. -/
noncomputable def answerLegacyTimePolynomial : Polynomial ℕ :=
  C (18000 * uniformAnswerLayout.const + 1000) *
    (X + 1)

private theorem input_length_le_bitSize (j : Job) :
    j.bits.length + 2 ≤ bitSize (inputWords j) := by
  have h := Lax759944Proofs.Encoding.length_le_bitSize (inputWords j)
  have hlen : (inputWords j).length = j.bits.length + 2 := by
    simp only [inputWords, bitWords, List.length_cons, List.length_map]
  rwa [hlen] at h

private theorem coordinate_size_le_bitSize (j : Job) :
    Nat.size (j.n + j.gates * 4) + 1 ≤
      bitSize (inputWords j) := by
  have hmem : j.n + j.gates * 4 ∈ inputWords j := by
    simp [inputWords]
  have h := Lax759944Proofs.Encoding.bits_length_add_one_le_bitSize_of_mem
    hmem
  simpa [Nat.size_eq_bits_len] using h

private theorem answerWordPolynomial_eval (j : Job) :
    answerWordPolynomial.eval (bitSize (inputWords j)) =
      4 * bitSize (inputWords j) +
        Lax109476Proofs.RamTransfer.layoutAllowance
          uniformAnswerLayout + 64 := by
  simp [answerWordPolynomial, Nat.add_assoc]

/-- The polynomial word budget suffices for the actual compiled RAM at
all canonical typed jobs. -/
theorem decoder_required_width_le_polynomial (j : Job) :
    Nat.size (circuitAnswerWordBound
      (j.n + j.gates * 4) j.bits) +
      Lax109476Proofs.RamTransfer.layoutAllowance
        uniformAnswerLayout ≤
      answerWordPolynomial.eval (bitSize (inputWords j)) := by
  have hbits := input_length_le_bitSize j
  have hcoord := coordinate_size_le_bitSize j
  have hwidth := circuitAnswerWordBound_size_le
    (j.n + j.gates * 4) j.bits
  rw [answerWordPolynomial_eval]
  omega

private theorem budget_large (j : Job) :
    bitSize (inputWords j) + 7 ≤
      answerWordPolynomial.eval (bitSize (inputWords j)) := by
  rw [answerWordPolynomial_eval]
  omega

private theorem input_output_fit (j : Job) :
    FitsInWords
      (answerWordPolynomial.eval (bitSize (inputWords j)))
      ((inputWords j).length :: inputWords j ++ outputWords j) := by
  let x := inputWords j
  let y := outputWords j
  have hlarge : bitSize x + 7 ≤ answerWordPolynomial.eval (bitSize x) :=
    budget_large j
  have hpow : 2 ^ (bitSize x + 1) ≤ 2 ^ answerWordPolynomial.eval (bitSize x) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  intro a ha
  rcases List.mem_cons.mp ha with hhead | htail
  · subst a
    exact (Lax759944Proofs.Encoding.length_lt_two_pow_bitSize_add_one x).trans_le
      hpow
  · rcases List.mem_append.mp htail with hin | hout
    · exact (Lax759944Proofs.Encoding.mem_lt_two_pow_bitSize_add_one hin).trans_le
        hpow
    · have htwo : 1 < 2 ^ answerWordPolynomial.eval (bitSize x) := by
        have hpositive : 1 ≤
            answerWordPolynomial.eval (bitSize x) := by
          omega
        exact (by norm_num : 1 < 2 ^ 1).trans_le
          (Nat.pow_le_pow_right (by decide) hpositive)
      dsimp [y, outputWords, bitWords] at hout
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hout
      change bitWord b < 2 ^ answerWordPolynomial.eval (bitSize x)
      cases b
      · exact (show 0 ≤ 1 by decide).trans_lt htwo
      · exact htwo

/-- A concrete finite TM2 witness for the typed canonical answer domain.
The machine simulates the one fixed compiled RAM program at the width
supplied by the typed job's polynomial word budget. -/
noncomputable def canonicalAnswerFiniteComputer :
    FairDivision.Optimization.FiniteTM2.FiniteComputer
      (fun j : Job => encode (inputWords j)) encode outputWords := by
  apply Classical.choice
  apply FairDivision.Optimization.FiniteRamToTM.of_uniform_current_runs
    inputWords id outputWords answerProgram answerWordPolynomial
    (C uniformAnswerLayout.const * (C 1000 * X + 100) + 1)
  intro j
  refine ⟨input_output_fit j, ?_⟩
  intro width hWidth
  obtain ⟨t, ht, hRun⟩ := uniformCircuitAnswerRAM_runsTo_atWidth j.circuit j.bits width
    ((decoder_required_width_le_polynomial j).trans hWidth)
  refine ⟨t, ?_, by simpa [answerProgram, inputWords, outputWords] using hRun⟩
  have hLen := input_length_le_bitSize j
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_ofNat, eval_one]
  have hSteps : 1000 * j.bits.length + 100 ≤ 1000 * bitSize (inputWords j) + 100 := by
    omega
  exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hSteps) 1)

noncomputable def canonicalAnswerTM2 :
    Turing.TM2ComputableInPolyTime
      (fun j : Job => encode (inputWords j)) encode outputWords :=
  canonicalAnswerFiniteComputer.toTM2ComputableInPolyTime

theorem canonicalAnswer_finitePolytime :
    FairDivision.Optimization.FiniteTM2.FinitePolytime
      (fun j : Job => encode (inputWords j)) encode outputWords := ⟨canonicalAnswerFiniteComputer⟩

theorem canonicalAnswerBoolean_finitePolytime :
    FairDivision.Optimization.FiniteTM2.FinitePolytime
      (fun j : Job => encode (inputWords j))
      (fun bits : List Bool => encode (bitWords bits)) answerBits :=
  FairDivision.Optimization.PolytimeDomainTransport.finiteChangeOutput
    canonicalAnswer_finitePolytime (fun _ => rfl)

noncomputable def canonicalAnswerBooleanFiniteComputer :
    FairDivision.Optimization.FiniteTM2.FiniteComputer
      (fun j : Job => encode (inputWords j))
      (fun bits : List Bool => encode (bitWords bits)) answerBits :=
  Classical.choice canonicalAnswerBoolean_finitePolytime

noncomputable def canonicalAnswerBooleanTM2 :
    Turing.TM2ComputableInPolyTime
      (fun j : Job => encode (inputWords j))
      (fun bits : List Bool => encode (bitWords bits)) answerBits :=
  canonicalAnswerBooleanFiniteComputer.toTM2ComputableInPolyTime

end CircuitAnswerCanonicalTM2
end FairDivision.FE.Hardness
