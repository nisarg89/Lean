import ArithmeticPrograms.RAM.FiniteRamToTM
import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZPublicFrameSentinelRAMExecution
import Lax759944Proofs.RamToTM.Polytime
import Lax759944Proofs.TapeRamNativeLowering
import Lax759944Proofs.Encoding
import Mathlib.Tactic

/-!
# Finite TM2 for the public paired-answer frame conversion

The public answer input domain is a pair of Boolean words, encoded by
`offsetHZAnswerPairBits`. Its outer source-length header is therefore
canonical for every element of the domain. One fixed guarded IMP+
program removes that header and inserts the fixed numeric sentinel cell.
This file lowers that program to the pinned finite TM2 interpreter and
uses a linear polynomial binary-word budget. Source-circuit and HZ-answer
contents remain completely arbitrary.

The TM2 input/output alphabet here is the pinned `encode` of natural
word lists. Converting the released Boolean input/output alphabet to
that numeric alphabet is a separate, explicit model bridge; this file
does not assert the public `FixedScaleHZAnswerTM2Polytime` obligation.


-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace FairDivision.FE.Hardness
namespace HZPublicFrameSentinelTM2

open Lax759944.BinaryWordEncoding
open Lax759944Proofs.Legacy.RamPolytime
open Lax759944Proofs.RamToTM
open Lax808846Proofs.Compile
open Lax808846Proofs.Imp
open LiteralBitEmitterRAM
open HZPublicFrameSentinelRAMExecution
open Polynomial
open Turing TM2

private def frameProgram : Lax808846.Ram.Program :=
  compileProgram frameLayout
    HZPublicFrameSentinelNumericRAM.publicFrameToSentinelNumericRAM

/-- A linear binary-word allowance for the fixed public frame packer. -/
noncomputable def frameWordPolynomial : Polynomial ℕ :=
  C 2 * X +
    C (Lax109476Proofs.RamTransfer.layoutAllowance
      frameLayout + 30)

/-- A linear legacy-RAM time allowance after native input buffering. -/
noncomputable def frameLegacyTimePolynomial : Polynomial ℕ :=
  C (5000 * frameLayout.const + 1000) *
    (X + 1)

private theorem frameWordPolynomial_eval
    (words : List Bool × List Bool) :
    frameWordPolynomial.eval
      (bitSize (inputWords words)) =
      2 * bitSize (inputWords words) +
        Lax109476Proofs.RamTransfer.layoutAllowance
          frameLayout + 30 := by
  simp [frameWordPolynomial, Nat.add_assoc]

private theorem frameLegacyTimePolynomial_eval
    (words : List Bool × List Bool) :
    frameLegacyTimePolynomial.eval
      (bitSize (inputWords words)) =
      (5000 * frameLayout.const + 1000) *
        (bitSize (inputWords words) + 1) := by
  simp [frameLegacyTimePolynomial]

private theorem input_length_le_bitSize
    (words : List Bool × List Bool) :
    (inputWords words).length ≤
      bitSize (inputWords words) :=
  Lax759944Proofs.Encoding.length_le_bitSize _

/-- The physical value bound has exactly linear binary width. -/
theorem physicalWordBound_size
    (words : List Bool × List Bool) :
    Nat.size (physicalWordBound words) =
      (inputWords words).length + 11 := by
  simp [physicalWordBound, Nat.size_pow]

/-- The polynomial word budget dominates the actual physical bound
and every address in the automatic compiler layout. -/
theorem frame_required_width_le_polynomial
    (words : List Bool × List Bool) :
    Nat.size (physicalWordBound words) +
      Lax109476Proofs.RamTransfer.layoutAllowance
        frameLayout ≤
      frameWordPolynomial.eval
        (bitSize (inputWords words)) := by
  rw [physicalWordBound_size,
    frameWordPolynomial_eval]
  have hlen := input_length_le_bitSize words
  omega

private theorem frame_budget_large
    (words : List Bool × List Bool) :
    bitSize (inputWords words) + 7 ≤
      frameWordPolynomial.eval
        (bitSize (inputWords words)) := by
  rw [frameWordPolynomial_eval]
  omega

/-- The public frame's natural input cells and the packed output cells
fit the simulator's chosen binary word width. -/
theorem input_output_fit
    (words : List Bool × List Bool) :
    FitsInWords
      (frameWordPolynomial.eval
        (bitSize (inputWords words)))
      (((inputWords words).length ::
        inputWords words) ++ outputWords words) := by
  let x := inputWords words
  let P := bitSize x
  let w := frameWordPolynomial.eval P
  have hlarge : P + 7 ≤ w := by
    simpa [x, P, w] using
      frame_budget_large words
  have hpow : 2 ^ (P + 1) ≤ 2 ^ w :=
    Nat.pow_le_pow_right (by decide)
      (by omega)
  have hone : 1 < 2 ^ w := by
    have hpos : 1 ≤ w := by omega
    exact (by norm_num : 1 < 2 ^ 1).trans_le
      (Nat.pow_le_pow_right (by decide) hpos)
  have htwo : 2 < 2 ^ w := by
    have hfour : 2 ^ 2 ≤ 2 ^ w :=
      Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hfour
    omega
  intro a ha
  rcases List.mem_append.mp ha with hin | hout
  · rcases List.mem_cons.mp hin with hhead | hbit
    · subst a
      exact
        (Lax759944Proofs.Encoding.length_lt_two_pow_bitSize_add_one x).trans_le
          hpow
    · exact
        (Lax759944Proofs.Encoding.mem_lt_two_pow_bitSize_add_one hbit).trans_le
          hpow
  · dsimp [outputWords, bitWords] at hout
    rcases List.mem_append.mp hout with hsource | hanswer
    · obtain ⟨b, _, rfl⟩ :=
        List.mem_map.mp hsource
      cases b
      · exact (by decide : 0 < 2).trans htwo
      · exact hone
    · rcases List.mem_cons.mp hanswer with hlength | hbit
      · subst a
        exact htwo
      · obtain ⟨b, _, rfl⟩ :=
          List.mem_map.mp hbit
        cases b
        · exact (by decide : 0 < 2).trans htwo
        · exact hone

/-- The fixed physical instruction count is linear in the encoded
public paired-input length. -/
theorem framePhysicalCost_le_input
    (words : List Bool × List Bool) :
    3 +
      (((100 * (Nat.size words.1.length + 1) + 14) +
        (44 * Nat.size words.1.length + 22)) +
        (11 * (words.1.length +
          words.2.length) + 22)) ≤
      200 * ((inputWords words).length + 1) := by
  have hlength := inputWords_length words
  omega

private theorem current_run_at_simulation_width
    (words : List Bool × List Bool) :
    let x := inputWords words
    let v :=
      (polynomialSimpleMajorant
        frameWordPolynomial).eval (bitSize x)
    ∃ t ≤ frameLayout.const *
        (3 +
          (((100 * (Nat.size words.1.length + 1) + 14) +
            (44 * Nat.size words.1.length + 22)) +
            (11 * (words.1.length +
              words.2.length) + 22))) + 1,
      Lax808846.Ram.RunsTo v frameProgram
        (x.length :: x) (outputWords words) t := by
  let x := inputWords words
  let v :=
    (polynomialSimpleMajorant
      frameWordPolynomial).eval (bitSize x)
  have hmajor :
      frameWordPolynomial.eval (bitSize x) ≤ v :=
    polynomial_eval_le_simpleMajorant _ _
  have hwidth :
      Nat.size (physicalWordBound words) +
        Lax109476Proofs.RamTransfer.layoutAllowance
          frameLayout ≤ v :=
    (frame_required_width_le_polynomial words).trans
      hmajor
  obtain ⟨t, ht, hr⟩ :=
    compiledFramePack_runsTo_atWidth
      words v hwidth
  refine ⟨t, ht, ?_⟩
  simpa [x, v, frameProgram] using hr

private theorem legacy_run_at_simulation_width
    (words : List Bool × List Bool) :
    let x := inputWords words
    let v :=
      (polynomialSimpleMajorant
        frameWordPolynomial).eval (bitSize x)
    ∃ t ≤ frameLegacyTimePolynomial.eval
        (bitSize x),
      Lax759944Proofs.Legacy.Ram.RunsTo (v + 1)
        (Lax759944Proofs.TapeRamNativeLowering.lower
          frameProgram)
        (x.length :: x) (outputWords words) t := by
  let x := inputWords words
  let P := bitSize x
  let v :=
    (polynomialSimpleMajorant
      frameWordPolynomial).eval P
  have hmajor :
      frameWordPolynomial.eval P ≤ v :=
    polynomial_eval_le_simpleMajorant _ _
  have hlarge : P + 7 ≤ v :=
    (show P + 7 ≤ frameWordPolynomial.eval P from frame_budget_large words).trans hmajor
  have hfitPoly := input_output_fit words
  have hfit :
      ∀ a ∈ x.length :: x,
        a < 2 ^ v := by
    intro a ha
    exact (hfitPoly a
      (List.mem_append_left _ ha)).trans_le
        (Nat.pow_le_pow_right (by decide)
          hmajor)
  have hcap : x.length + 33 < 2 ^ v := by
    have hx :=
      Lax759944Proofs.Encoding.length_le_bitSize x
    have hbase :=
      Nat.lt_two_pow_self (n := P + 1)
    have hpow :
        2 ^ (P + 1) * 64 ≤ 2 ^ v := by
      have he :
          2 ^ (P + 1) * 64 =
            2 ^ (P + 7) := by
        calc
          2 ^ (P + 1) * 64 =
              2 ^ ((P + 1) + 6) := by
                norm_num [pow_add]
          _ = 2 ^ (P + 7) := rfl
      rw [he]
      exact Nat.pow_le_pow_right
        (by decide) hlarge
    omega
  obtain ⟨t, ht, hcurrent⟩ :=
    current_run_at_simulation_width words
  obtain ⟨u, hu, hlegacy⟩ :=
    Lax759944Proofs.TapeRamNativeLowering.runsTo
      frameProgram v x (outputWords words) t
      hfit hcap hcurrent
  refine ⟨u, ?_, hlegacy⟩
  rw [frameLegacyTimePolynomial_eval]
  have hlen := input_length_le_bitSize words
  change x.length ≤ P at hlen
  have hcost := framePhysicalCost_le_input words
  have hmachineTime :
      u ≤ 18 *
        (frameLayout.const * (200 * (P + 1)) + 1) +
        6 * (P + 1) + 26 := by
    have hlength : x.length + 1 ≤ P + 1 := Nat.add_le_add_right hlen 1
    have hcost' :
        3 +
          (((100 * (Nat.size words.1.length + 1) + 14) +
            (44 * Nat.size words.1.length + 22)) +
            (11 * (words.1.length +
              words.2.length) + 22)) ≤
          200 * (P + 1) := by
      exact hcost.trans (Nat.mul_le_mul_left 200 (Nat.add_le_add_right hlen 1))
    have hmul := Nat.mul_le_mul_left
      frameLayout.const hcost'
    have hsteps := ht.trans (Nat.add_le_add_right hmul 1)
    exact hu.trans (Nat.add_le_add_right
      (Nat.add_le_add (Nat.mul_le_mul_left 18 hsteps) (Nat.mul_le_mul_left 6 hlength)) 26)
  have hsimple :
      18 *
        (frameLayout.const * (200 * (P + 1)) + 1) +
        6 * (P + 1) + 26 ≤
      (5000 * frameLayout.const + 1000) *
        (P + 1) := by
    nlinarith
  exact hmachineTime.trans hsimple

/-- One fixed finite TM2 simulates the compiled public frame packer
for every pair of Boolean source and answer words. -/
noncomputable def pairedSentinelPackFiniteComputer :
    FairDivision.Optimization.FiniteTM2.FiniteComputer
      (fun words : List Bool × List Bool => encode (inputWords words)) encode outputWords := by
  apply Classical.choice
  apply FairDivision.Optimization.FiniteRamToTM.of_uniform_current_runs
    inputWords id outputWords frameProgram frameWordPolynomial
    (C frameLayout.const * C 200 * (X + 1) + 1)
  intro words
  refine ⟨input_output_fit words, ?_⟩
  intro width hWidth
  obtain ⟨t, ht, hRun⟩ := compiledFramePack_runsTo_atWidth words width
    ((frame_required_width_le_polynomial words).trans hWidth)
  refine ⟨t, ?_, by simpa [frameProgram] using hRun⟩
  have hCost := framePhysicalCost_le_input words
  have hLen := input_length_le_bitSize words
  have hMul := Nat.mul_le_mul_left frameLayout.const hCost
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_one]
  nlinarith

noncomputable def pairedSentinelPackTM2 :
    Turing.TM2ComputableInPolyTime
      (fun words : List Bool × List Bool => encode (inputWords words)) encode outputWords :=
  pairedSentinelPackFiniteComputer.toTM2ComputableInPolyTime

theorem pairedSentinelPack_finitePolytime :
    FairDivision.Optimization.FiniteTM2.FinitePolytime
      (fun words : List Bool × List Bool => encode (inputWords words)) encode outputWords :=
  ⟨pairedSentinelPackFiniteComputer⟩

end HZPublicFrameSentinelTM2
end FairDivision.FE.Hardness
