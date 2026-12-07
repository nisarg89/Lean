import ArithmeticPrograms.RAM.FiniteRamToTM
import FairDivision.Markets.HyllandZeckhauser.CircuitGraph.HardnessThresholdCircuitTotalGraphCanonicalRAM
import Lax759944Proofs.Encoding
import Mathlib.Tactic

/-!
# Finite polynomial TM2 for all Boolean circuit source words

The fixed guarded graph program has a total bounded RAM run for every
Boolean source word. The pinned RAM-to-TM2 interpreter turns that
single program into a finite machine with polynomial width and time.
Canonical promised words have the exact graph output by the separate
accepted-path theorem.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace FairDivision.FE.Hardness
namespace CircuitTotalGraphTM2

open Lax759944.BinaryWordEncoding
open Lax759944Proofs.Legacy.RamPolytime
open Lax808846Proofs.Compile
open CircuitTotalPhysicalGraphRAM
open CircuitTotalGraphRAMExecution
open CircuitTotalGraphCanonicalRAM
open LiteralBitEmitterRAM
open Polynomial
open Turing TM2

private def graphProgram : Lax808846.Ram.Program :=
  compileProgram totalGraphLayout
    totalCircuitGraphProgram

/-- A fixed machine word-width polynomial for all Boolean source
words. -/
noncomputable def graphWordPolynomial : Polynomial ℕ :=
  C (10000 +
    Lax109476Proofs.RamTransfer.layoutAllowance
      totalGraphLayout + 64) *
      (X + 1) ^ 2

/-- A fixed legacy RAM time polynomial after the pinned lowering. -/
noncomputable def graphLegacyTimePolynomial : Polynomial ℕ :=
  C (200000000 * totalGraphLayout.const +
    10000) * (X + 1) ^ 2

private theorem graphWordPolynomial_eval
    (bits : List Bool) :
    graphWordPolynomial.eval
      (bitSize (bitWords bits)) =
      (10000 +
        Lax109476Proofs.RamTransfer.layoutAllowance
          totalGraphLayout + 64) *
        (bitSize (bitWords bits) + 1) ^ 2 := by
  simp only [graphWordPolynomial, eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one]

/-- The all-word source arithmetic and fixed layout fit the declared
polynomial machine width. -/
theorem graph_required_width_le_polynomial
    (bits : List Bool) :
    Nat.size (totalGraphWordBound bits) +
      Lax109476Proofs.RamTransfer.layoutAllowance
        totalGraphLayout ≤
      graphWordPolynomial.eval
        (bitSize (bitWords bits)) := by
  let Q := (bitSize (bitWords bits) + 1) ^ 2
  let A := Lax109476Proofs.RamTransfer.layoutAllowance totalGraphLayout
  have hlen : bits.length ≤ bitSize (bitWords bits) := by
    simpa [bitWords] using Lax759944Proofs.Encoding.length_le_bitSize (bitWords bits)
  have hQ : (bits.length + 1) ^ 2 ≤ Q :=
    Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) 2
  have hQpos : 1 ≤ Q := Nat.pow_pos (Nat.zero_lt_succ _)
  have hsize : Nat.size (totalGraphWordBound bits) ≤ totalGraphWordBound bits :=
    Lax109476Proofs.RationalSizeBounds.size_le_self _
  rw [graphWordPolynomial_eval]
  change Nat.size (totalGraphWordBound bits) + A ≤ (10000 + A + 64) * Q
  calc
    _ ≤ 10000 * Q + 1 + A := Nat.add_le_add_right
      (hsize.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 10000 hQ) 1)) _
    _ ≤ 10000 * Q + (A + 64) * Q := by
      have hOnce : A + 64 ≤ (A + 64) * Q := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (A + 64) hQpos
      omega
    _ = (10000 + A + 64) * Q := by ring

private theorem graph_budget_large (bits : List Bool) :
    bitSize (bitWords bits) + 1 ≤ graphWordPolynomial.eval (bitSize (bitWords bits)) := by
  rw [graphWordPolynomial_eval]
  let P := bitSize (bitWords bits) + 1
  have hp : 1 ≤ P := by dsimp [P]; omega
  calc
    P ≤ P ^ 2 := by simpa only [pow_two, Nat.mul_one] using Nat.mul_le_mul_left P hp
    _ ≤ _ := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (P ^ 2)
        (show 1 ≤ 10000 + Lax109476Proofs.RamTransfer.layoutAllowance totalGraphLayout + 64 by omega)

/-- Both the prefixed Boolean input and the total graph output fit
the interpreter's numeric word width. -/
private theorem input_output_fit
    (bits : List Bool) :
    FitsInWords
      (graphWordPolynomial.eval
        (bitSize (bitWords bits)))
      ((bitWords bits).length ::
        bitWords bits ++
          totalGraphOutputWords bits) := by
  let x := bitWords bits
  have hlarge : bitSize x + 1 ≤ graphWordPolynomial.eval (bitSize x) := graph_budget_large bits
  have hpow : 2 ^ (bitSize x + 1) ≤ 2 ^ graphWordPolynomial.eval (bitSize x) :=
    Nat.pow_le_pow_right (by decide) hlarge
  have hone : 1 < 2 ^ graphWordPolynomial.eval (bitSize x) := by
    exact (show 1 < 2 ^ 1 by decide).trans_le
      (Nat.pow_le_pow_right (by decide) ((Nat.le_add_left 1 (bitSize x)).trans hlarge))
  intro a ha
  rcases List.mem_cons.mp ha with
    hhead | htail
  · subst a
    exact
      (Lax759944Proofs.Encoding.length_lt_two_pow_bitSize_add_one
        x).trans_le hpow
  · rcases List.mem_append.mp htail with
      hin | hout
    · exact
        (Lax759944Proofs.Encoding.mem_lt_two_pow_bitSize_add_one
          hin).trans_le hpow
    · let τ := Classical.choose
        (totalCircuitGraph_initial_run bits)
      have hresult :=
        (Classical.choose_spec
          (totalCircuitGraph_initial_run bits)).2
      change a ∈ τ.out at hout
      rcases hresult with hbad | hgood
      · rw [hbad.2] at hout
        simp at hout
      · rcases hgood with
          ⟨n, m, C, _, _, houtput⟩
        rw [houtput] at hout
        obtain ⟨b, _, rfl⟩ :=
          List.mem_map.mp hout
        cases b
        · exact (show 0 < 1 by decide).trans hone
        · exact hone

/-- Current-RAM instruction envelope, before the shared two-stage lowering. -/
noncomputable def graphCurrentTimePolynomial : Polynomial ℕ :=
  C totalGraphLayout.const * C 10102000 * (X + 1) ^ 2 + 1

/-- The actual graph machine retains finite alphabets through native
input lowering, cell-to-microcode compilation and the shared simulator. -/
noncomputable def allWordGraphFiniteComputer :
    FairDivision.Optimization.FiniteTM2.FiniteComputer
      (fun bits : List Bool => encode (bitWords bits)) encode totalGraphOutputWords := by
  apply Classical.choice
  apply FairDivision.Optimization.FiniteRamToTM.of_uniform_current_runs
    bitWords id totalGraphOutputWords graphProgram graphWordPolynomial graphCurrentTimePolynomial
  intro bits
  refine ⟨input_output_fit bits, ?_⟩
  intro width hWidth
  obtain ⟨t, ht, hRun⟩ := totalCircuitGraphRAM_runsTo_atWidth bits width
    ((graph_required_width_le_polynomial bits).trans hWidth)
  refine ⟨t, ?_, by simpa only [graphProgram, bitWords, List.length_map, id] using hRun⟩
  have hLength : bits.length ≤ bitSize (bitWords bits) := by
    simpa [bitWords] using Lax759944Proofs.Encoding.length_le_bitSize (bitWords bits)
  have hCost : totalGraphRunCost bits ≤ 10102000 * (bits.length + 1) ^ 2 := by
    let length := bits.length + 1
    have one_le_length : 1 ≤ length := Nat.zero_lt_succ _
    have length_le_square : length ≤ length ^ 2 := by
      simpa only [pow_two, Nat.mul_one] using Nat.mul_le_mul_left length one_le_length
    have one_le_square : 1 ≤ length ^ 2 := one_le_length.trans length_le_square
    change 1000 * length + 1100 + 10000000 * length ^ 2 + 100 ≤ 10102000 * length ^ 2
    omega
  have hSquare : (bits.length + 1) ^ 2 ≤ (bitSize (bitWords bits) + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have hBound := Nat.mul_le_mul_left totalGraphLayout.const
    (hCost.trans (Nat.mul_le_mul_left 10102000 hSquare))
  simp only [graphCurrentTimePolynomial, eval_add, eval_mul, eval_C, eval_pow,
    eval_X, eval_one]
  rw [Nat.mul_assoc]
  exact ht.trans (Nat.add_le_add_right hBound 1)

/-- The existing public machine API forgets only the attached alphabet witness. -/
noncomputable def allWordGraphTM2 :
    Turing.TM2ComputableInPolyTime
      (fun bits : List Bool => encode (bitWords bits)) encode totalGraphOutputWords :=
  allWordGraphFiniteComputer.toTM2ComputableInPolyTime

theorem allWordGraph_finitePolytime :
    FairDivision.Optimization.FiniteTM2.FinitePolytime
      (fun bits : List Bool => encode (bitWords bits)) encode totalGraphOutputWords :=
  ⟨allWordGraphFiniteComputer⟩

/-- On a well-formed canonical source, the all-word finite TM2 output
is the public threshold graph word. -/
theorem allWordGraphTM2_canonical_output
    {n m : ℕ} (C : PureCircuit n m)
    (hC : C.WellFormed) :
    totalGraphOutputWords
      (pureCircuitBits C) =
        bitWords
          (thresholdGraphBits
            (thresholdGraphOfPureCircuit C)) := by
  let bits := pureCircuitBits C
  let τ := Classical.choose
    (totalCircuitGraph_initial_run bits)
  have hr :=
    (Classical.choose_spec
      (totalCircuitGraph_initial_run bits)).1
  exact totalCircuitGraph_initial_run_canonical_output
    C hC τ hr

end CircuitTotalGraphTM2
end FairDivision.FE.Hardness
