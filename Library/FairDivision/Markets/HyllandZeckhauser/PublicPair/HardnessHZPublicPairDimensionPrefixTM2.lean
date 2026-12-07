import ArithmeticPrograms.RAM.FiniteRamToTM
import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZPublicPairDimensionPrefixRAMExecution
import Lax759944Proofs.RamToTM.Polytime
import Lax759944Proofs.Encoding
import Mathlib.Tactic

/-!
# Finite TM2 for the dimension-guarded numeric postprocessor

The actual fixed compiled RAM scans two Boolean segments and handles
unrestricted numeric dimensions between them. Its word width is linear
in the pinned binary encoding size.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace FairDivision.FE.Hardness
namespace HZPublicPairDimensionPrefixTM2

open Lax759944.BinaryWordEncoding
open Lax759944Proofs.Legacy.RamPolytime
open Lax759944Proofs.RamToTM
open Lax808846Proofs.Compile
open Lax808846Proofs.Imp
open LiteralBitEmitterRAM
open HZPublicPairDimensionPrefixRAMExecution
open Polynomial
open Turing TM2

private def postProgram : Lax808846.Ram.Program :=
  program

/-- The compiled word width is linear in the encoded input size. -/
noncomputable def postWordPolynomial : Polynomial ℕ :=
  C 2 * X +
    C (Lax109476Proofs.RamTransfer.layoutAllowance
      layout + 40)

noncomputable def postLegacyTimePolynomial : Polynomial ℕ :=
  C (3000 * layout.const + 1000) * (X + 1)

private theorem postWordPolynomial_eval (j : Job) :
    postWordPolynomial.eval (bitSize (inputWords j)) =
      2 * bitSize (inputWords j) +
        Lax109476Proofs.RamTransfer.layoutAllowance
          layout + 40 := by
  simp [postWordPolynomial, Nat.add_assoc]

private theorem input_length_le_bitSize (j : Job) :
    (inputWords j).length ≤ bitSize (inputWords j) :=
  Lax759944Proofs.Encoding.length_le_bitSize _

theorem physicalWordBound_size (j : Job) :
    Nat.size (physicalWordBound j) =
      bitSize (inputWords j) + 21 := by
  simp [physicalWordBound, Nat.size_pow]

theorem required_width_le_polynomial (j : Job) :
    Nat.size (physicalWordBound j) +
      Lax109476Proofs.RamTransfer.layoutAllowance
        layout ≤
      postWordPolynomial.eval (bitSize (inputWords j)) := by
  rw [physicalWordBound_size, postWordPolynomial_eval]
  omega

private theorem budget_large (j : Job) :
    bitSize (inputWords j) + 7 ≤
      postWordPolynomial.eval (bitSize (inputWords j)) := by
  rw [postWordPolynomial_eval]
  omega

/-- Every emitted value is either a copied input dimension, a count
bounded by input length, or a Boolean numeric cell. -/
theorem input_output_fit (j : Job) :
    FitsInWords
      (postWordPolynomial.eval (bitSize (inputWords j)))
      (((inputWords j).length :: inputWords j) ++
        outputWords j) := by
  let x := inputWords j
  let P := bitSize x
  let w := postWordPolynomial.eval P
  have hlarge : P + 7 ≤ w := by
    simpa [x, P, w] using budget_large j
  have hpow : 2 ^ (P + 1) ≤ 2 ^ w :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hinput : ∀ u ∈ x, u < 2 ^ w := by
    intro u hu
    exact
      (Lax759944Proofs.Encoding.mem_lt_two_pow_bitSize_add_one
        hu).trans_le hpow
  have hlen : x.length < 2 ^ w :=
    (Lax759944Proofs.Encoding.length_lt_two_pow_bitSize_add_one
      x).trans_le hpow
  have hone : 1 < 2 ^ w := by
    have hpos : 1 ≤ w := by omega
    exact (by norm_num : 1 < 2 ^ 1).trans_le
      (Nat.pow_le_pow_right (by decide) hpos)
  have hbit {bits : List Bool} {a : ℕ}
      (ha : a ∈ bitWords bits) : a < 2 ^ w := by
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    cases b
    · exact (show 0 < 1 by decide).trans hone
    · exact hone
  intro a ha
  rcases List.mem_append.mp ha with hin | hout
  · rcases List.mem_cons.mp hin with hhead | hword
    · subst a
      exact hlen
    · exact hinput a hword
  · dsimp [outputWords] at hout
    rcases List.mem_cons.mp hout with hn | hout
    · subst a
      apply hinput
      simp [x, inputWords,
        HZPublicPairDimensionGuardCodec.guardedTripleWords]
    rcases List.mem_cons.mp hout with hN | hout
    · subst a
      apply hinput
      simp [x, inputWords,
        HZPublicPairDimensionGuardCodec.guardedTripleWords]
    rcases List.mem_cons.mp hout with hcount | htapes
    · subst a
      have hle : j.graph.length ≤ x.length := by
        rw [HZPublicPairDimensionPrefixRAMExecution.input_length]
        omega
      exact hle.trans_lt hlen
    rcases List.mem_append.mp htapes with hgraph | hanswer
    · exact hbit hgraph
    · rcases List.mem_cons.mp hanswer with hcount | hbits
      · subst a
        have hle : j.answer.length ≤ x.length := by
          rw [HZPublicPairDimensionPrefixRAMExecution.input_length]
          omega
        exact lt_of_le_of_lt hle hlen
      · exact hbit hbits

private theorem physicalCost_le_input (j : Job) :
    12 * j.source.length + 23 * j.graph.length +
      11 * j.answer.length + 48 ≤
      100 * ((inputWords j).length + 1) := by
  rw [HZPublicPairDimensionPrefixRAMExecution.input_length]
  omega

/-- One fixed finite TM2 simulates the compiled public frame packer
for every pair of Boolean source and answer words. -/
noncomputable def dimensionPrefixPostprocessorFiniteComputer :
    FairDivision.Optimization.FiniteTM2.FiniteComputer
      (fun j : Job => encode (inputWords j)) encode outputWords := by
  apply Classical.choice
  apply FairDivision.Optimization.FiniteRamToTM.of_uniform_current_runs
    inputWords id outputWords postProgram postWordPolynomial
    (C layout.const * C 100 * (X + 1) + 1)
  intro j
  refine ⟨input_output_fit j, ?_⟩
  intro width hWidth
  obtain ⟨t, ht, hRun⟩ := compiled_runsTo_atWidth j width
    ((required_width_le_polynomial j).trans hWidth)
  refine ⟨t, ?_, by simpa [postProgram] using hRun⟩
  have hCost := physicalCost_le_input j
  have hLen := input_length_le_bitSize j
  have hMul := Nat.mul_le_mul_left layout.const hCost
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_one]
  nlinarith

noncomputable def dimensionPrefixPostprocessorTM2 :
    Turing.TM2ComputableInPolyTime
      (fun j : Job => encode (inputWords j)) encode outputWords :=
  dimensionPrefixPostprocessorFiniteComputer.toTM2ComputableInPolyTime

theorem dimensionPrefixPostprocessor_finitePolytime :
    FairDivision.Optimization.FiniteTM2.FinitePolytime
      (fun j : Job => encode (inputWords j)) encode outputWords :=
  ⟨dimensionPrefixPostprocessorFiniteComputer⟩

end HZPublicPairDimensionPrefixTM2
end FairDivision.FE.Hardness
