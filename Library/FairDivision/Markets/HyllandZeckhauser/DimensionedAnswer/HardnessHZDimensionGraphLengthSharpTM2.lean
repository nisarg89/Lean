import ArithmeticPrograms.RAM.FiniteRamToTM
import FairDivision.Markets.HyllandZeckhauser.DimensionedAnswer.HardnessHZDimensionGraphLengthSharpPolynomial
import FairDivision.Markets.HyllandZeckhauser.DimensionedAnswer.HardnessHZDimensionGraphLengthSharpCompiledRAM
import Lax759944Proofs.RamToTM.Polytime
import Lax759944Proofs.Encoding

/-!
# A finite TM2 for the dimension-carried all-Boolean answer stage

The graph-length answer guard lowers to one finite TM2 on the framed
output of the total circuit graph producer. The machine returns an empty
default on rejected source words and degree-invalid graph words.


-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace FairDivision.FE.Hardness
namespace HZDimensionGraphLengthSharpTM2

open Lax759944.BinaryWordEncoding
open Lax759944Proofs.Legacy.RamPolytime
open Lax759944Proofs.RamToTM
open Lax808846Proofs.Compile
open LiteralBitEmitterRAM
open HZGraphWordPreprocessorRAM
open HZGraphLengthAnswerFrame
open HZAllBooleanSourceAnswerRAM
open HZGuardedGraphWorkspaceSelector
open HZGuardedGraphBackendRAM
open HZDimensionGraphLengthAllWordSelector
open HZDimensionGraphLengthAllWordInitial
open ThresholdMarketScale
open Polynomial
open Turing TM2

structure Job where
  sourceBits : List Bool
  answerBits : List Bool

noncomputable def inputWords (j : Job) : List ℕ :=
  allWordDimensionGraphLengthPayload j.sourceBits j.answerBits

noncomputable def outputWords (j : Job) : List ℕ :=
  claimThreeReleaseScale.allWordDimensionAnswerWords
    j.sourceBits j.answerBits

private def answerProgram : Lax808846.Ram.Program :=
  claimThreeReleaseScale.allWordDimensionAnswerProgram

/-- The constants are fixed once at the released market scale. -/
noncomputable def answerWordPolynomial : Polynomial ℕ :=
  C (2 * (graphHZResourceCoefficient
      claimThreeReleaseScale + 1200) +
    Lax109476Proofs.RamTransfer.layoutAllowance
      claimThreeReleaseScale.allWordDimensionAnswerLayout + 64) *
    (X + 1) ^ 2

noncomputable def answerLegacyTimePolynomial : Polynomial ℕ :=
  C (100 * claimThreeReleaseScale.allWordDimensionAnswerLayout.const *
      (graphHZResourceCoefficient
        claimThreeReleaseScale + 1200) + 1000) *
    (X + 1) ^ 3

private theorem input_length_le_bitSize (j : Job) :
    (inputWords j).length ≤ bitSize (inputWords j) :=
  Lax759944Proofs.Encoding.length_le_bitSize _

private theorem answerWordPolynomial_eval (j : Job) :
    answerWordPolynomial.eval (bitSize (inputWords j)) =
      (2 * (graphHZResourceCoefficient
          claimThreeReleaseScale + 1200) +
        Lax109476Proofs.RamTransfer.layoutAllowance
          claimThreeReleaseScale.allWordDimensionAnswerLayout + 64) *
        (bitSize (inputWords j) + 1) ^ 2 := by
  simp only [answerWordPolynomial, eval_mul, eval_C, eval_X, eval_add, eval_one, eval_pow]

/-- One polynomial binary-word width covers graph preparation and all
rational answer arithmetic. -/
theorem answer_required_width_le_polynomial (j : Job) :
    Nat.size (claimThreeReleaseScale.allWordDimensionAnswerBound
      j.sourceBits j.answerBits) +
      Lax109476Proofs.RamTransfer.layoutAllowance
        claimThreeReleaseScale.allWordDimensionAnswerLayout ≤
      answerWordPolynomial.eval
        (bitSize (inputWords j)) := by
  let P := bitSize (inputWords j)
  let Q := (P + 1) ^ 2
  let C := graphHZResourceCoefficient claimThreeReleaseScale + 1200
  let A := Lax109476Proofs.RamTransfer.layoutAllowance
    claimThreeReleaseScale.allWordDimensionAnswerLayout
  have hQ : 1 ≤ Q := Nat.pow_pos (Nat.zero_lt_succ _)
  have hwidth : Nat.size (claimThreeReleaseScale.allWordDimensionAnswerBound
        j.sourceBits j.answerBits) ≤ C * Q :=
    claimThreeReleaseScale.sharpDimensionAnswerBound_width_polynomial j.sourceBits j.answerBits
  have hAllowance : A ≤ A * Q := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left A hQ
  rw [answerWordPolynomial_eval]
  change _ ≤ (2 * C + A + 64) * Q
  calc
    _ ≤ C * Q + A * Q := Nat.add_le_add hwidth hAllowance
    _ = (C + A) * Q := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

private theorem answer_budget_large (j : Job) :
    bitSize (inputWords j) + 7 ≤
      answerWordPolynomial.eval
        (bitSize (inputWords j)) := by
  rw [answerWordPolynomial_eval]
  let P := bitSize (inputWords j)
  let Q := (P + 1) ^ 2
  have hbase : 1 ≤ P + 1 := by omega
  have hQ : P + 1 ≤ Q := by
    simpa only [Q, pow_two, Nat.mul_one] using Nat.mul_le_mul_left (P + 1) hbase
  calc
    P + 7 ≤ 64 * (P + 1) := by omega
    _ ≤ 64 * Q := Nat.mul_le_mul_left _ hQ
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

private theorem input_output_fit (j : Job) :
    FitsInWords
      (answerWordPolynomial.eval
        (bitSize (inputWords j)))
      ((inputWords j).length :: inputWords j ++
        outputWords j) := by
  let x := inputWords j
  let y := outputWords j
  have hlarge : bitSize x + 7 ≤ answerWordPolynomial.eval (bitSize x) :=
    answer_budget_large j
  have hpow : 2 ^ (bitSize x + 1) ≤ 2 ^ answerWordPolynomial.eval (bitSize x) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hinput : ∀ u ∈ x,
      u < 2 ^ answerWordPolynomial.eval (bitSize x) := by
    intro u hu
    exact
      (Lax759944Proofs.Encoding.mem_lt_two_pow_bitSize_add_one hu).trans_le
        hpow
  intro a ha
  rcases List.mem_cons.mp ha with hhead | htail
  · subst a
    exact
      (Lax759944Proofs.Encoding.length_lt_two_pow_bitSize_add_one x).trans_le
        hpow
  · rcases List.mem_append.mp htail with hin | hout
    · exact hinput a hin
    · have hB : 1 <
          2 ^ answerWordPolynomial.eval (bitSize x) := by
        have hpositive : 1 ≤
            answerWordPolynomial.eval (bitSize x) := by
          omega
        exact (by norm_num : 1 < 2 ^ 1).trans_le
          (Nat.pow_le_pow_right (by decide) hpositive)
      dsimp [y, outputWords,
        HZDimensionGraphLengthAllWordInitial.allWordDimensionAnswerWords]
        at hout
      let d := selectedDimensions j.sourceBits
      rcases List.mem_cons.mp hout with hd₀ | hout
      · subst a
        apply hinput
        dsimp [x, inputWords,
          allWordDimensionGraphLengthPayload]
        simp [d]
      rcases List.mem_cons.mp hout with hd₁ | hout
      · subst a
        apply hinput
        dsimp [x, inputWords,
          allWordDimensionGraphLengthPayload]
        simp [d]
      rcases sourceAnswerWords_empty_or_bits claimThreeReleaseScale
          j.sourceBits j.answerBits with hEmpty | ⟨bs, hBits⟩
      · simp [hEmpty] at hout
      · rw [hBits] at hout
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hout
        change bitWord b < 2 ^ answerWordPolynomial.eval (bitSize x)
        cases b
        · exact (show 0 ≤ 1 by decide).trans_lt hB
        · exact hB

/-- A concrete finite TM2 interpreter of the fixed graph-word HZ answer decoder. -/
noncomputable def allDimensionGraphLengthHZAnswerFiniteComputer :
    FairDivision.Optimization.FiniteTM2.FiniteComputer
      (fun j : Job => encode (inputWords j)) encode outputWords := by
  apply Classical.choice
  apply FairDivision.Optimization.FiniteRamToTM.of_uniform_current_runs
    inputWords id outputWords answerProgram answerWordPolynomial
    (C claimThreeReleaseScale.allWordDimensionAnswerLayout.const *
      C (graphHZResourceCoefficient claimThreeReleaseScale + 1200) * (X + 1) ^ 3 + 1)
  intro j
  refine ⟨input_output_fit j, ?_⟩
  intro width hWidth
  obtain ⟨t, ht, hRun⟩ := claimThreeReleaseScale.sharpDimensionAnswerProgram_runsTo_atWidth
    j.sourceBits j.answerBits width ((answer_required_width_le_polynomial j).trans hWidth)
  refine ⟨t, ?_, by simpa [answerProgram, inputWords, outputWords] using hRun⟩
  have hSource := claimThreeReleaseScale.sharpDimensionAnswerTime_bitSize_polynomial
    j.sourceBits j.answerBits
  have hMul := Nat.mul_le_mul_left claimThreeReleaseScale.allWordDimensionAnswerLayout.const hSource
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_one, eval_pow]
  simpa only [inputWords, Nat.mul_assoc] using ht.trans (Nat.add_le_add_right hMul 1)

noncomputable def allDimensionGraphLengthHZAnswerTM2 :
    Turing.TM2ComputableInPolyTime
      (fun j : Job => encode (inputWords j)) encode outputWords :=
  allDimensionGraphLengthHZAnswerFiniteComputer.toTM2ComputableInPolyTime

theorem allDimensionGraphLengthHZAnswer_finitePolytime :
    FairDivision.Optimization.FiniteTM2.FinitePolytime
      (fun j : Job => encode (inputWords j)) encode outputWords :=
  ⟨allDimensionGraphLengthHZAnswerFiniteComputer⟩

end HZDimensionGraphLengthSharpTM2
end FairDivision.FE.Hardness
