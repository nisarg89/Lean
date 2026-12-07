import Algorithms.Complexity.StrongSperner.Answer.HardnessStrongSpernerAnswerPairFrameRAM
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessIMPWordBoundMonotone
import ArithmeticPrograms.RAM.FiniteRamToTM
import Lax109476Proofs.RamAutomaticLayout
import Lax109476Proofs.RamTransfer
import Mathlib.Tactic

/-!
# One finite polynomial machine for the public source/assignment frame

The physical parser and two counted copies are compiled once. Their exact
uniform executions at every sufficient word width give a finite TM2 through
the shared native RAM simulator. Both component words are arbitrary; the
source and assignment promises are needed only by the subsequent extractor.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerAnswerPairFrameTM2

open Polynomial
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning Lax808846Proofs.Compile
open Lax759944.BinaryWordEncoding Lax759944.RamPolytime
open LiteralBitEmitterRAM StrongSpernerAnswerPairFrameRAM
open FairDivision.Optimization.FiniteTM2

abbrev Pair := List Bool × List Bool

def layout : Layout := Lax109476Proofs.RamAutomaticLayout.layout framePair

def program : Lax808846.Ram.Program := compileProgram layout framePair

noncomputable def wordPolynomial : Polynomial ℕ := C 2 * X +
  C (Lax109476Proofs.RamTransfer.layoutAllowance layout + 30)

noncomputable def timePolynomial : Polynomial ℕ := C (500 * layout.const) * (X + 1) + 1

/-- The public frame word bound is exponential only as a value: its
required binary width is linear in the ordinary encoded input size. -/
theorem physicalWordBound_size (words : Pair) :
    Nat.size (physicalWordBound words) = (inputWords words).length + 11 := by
  simp [physicalWordBound, Nat.size_pow]

theorem width_le_polynomial (words : Pair) :
    Nat.size (physicalWordBound words) +
        Lax109476Proofs.RamTransfer.layoutAllowance layout ≤
      wordPolynomial.eval (bitSize (inputWords words)) := by
  rw [physicalWordBound_size]
  have hLen := Lax759944Proofs.Encoding.length_le_bitSize (inputWords words)
  simp only [wordPolynomial, eval_add, eval_mul, eval_C, eval_X]
  omega

/-- Every numeric input or output cell is bounded by the number of
public input bits. In particular neither numeric header is a large
unary integer hidden from the input-size accounting. -/
theorem entry_le_input_length (words : Pair) (z : ℕ)
    (hz : z ∈ ((inputWords words).length :: inputWords words) ++ outputWords words) :
    z ≤ (inputWords words).length := by
  have hLen := inputWords_length words
  have hPos : 1 ≤ (inputWords words).length := by omega
  have hBit (bits : List Bool) (h : z ∈ bitWords bits) : z ≤ 1 := by
    obtain ⟨b, _, hb⟩ := List.mem_map.mp h
    rw [← hb]
    cases b <;> simp [bitWord]
  rcases List.mem_append.mp hz with hIn | hOut
  · rcases List.mem_cons.mp hIn with rfl | hIn
    · exact le_rfl
    · exact (hBit _ hIn).trans hPos
  · simp only [outputWords, List.mem_cons, List.mem_append] at hOut
    rcases hOut with (rfl | hOut) | (rfl | hOut)
    · omega
    · exact (hBit _ hOut).trans hPos
    · omega
    · exact (hBit _ hOut).trans hPos

theorem words_fit (words : Pair) :
    FitsInWords (wordPolynomial.eval (bitSize (inputWords words)))
      (((inputWords words).length :: inputWords words) ++ outputWords words) := by
  let W := wordPolynomial.eval (bitSize (inputWords words))
  have hLen := Lax759944Proofs.Encoding.length_le_bitSize (inputWords words)
  have hW : (inputWords words).length ≤ W := by
    dsimp [W, wordPolynomial]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    omega
  intro z hz
  exact ((entry_le_input_length words z hz).trans hW).trans_lt (Nat.lt_two_pow_self (n := W))

/-- The actual compiled parser works at every sufficiently large width;
the statement includes the simulator's ordinary outer length cell. -/
theorem runsTo_atWidth (words : Pair) (w : ℕ)
    (hw : Nat.size (physicalWordBound words) +
      Lax109476Proofs.RamTransfer.layoutAllowance layout ≤ w) :
    ∃ t ≤ layout.const * frameCost words + 1,
      Lax808846.Ram.RunsTo w program
        ((inputWords words).length :: inputWords words) (outputWords words) t := by
  let B := physicalWordBound words
  let v := Nat.size B
  have hB : 2 < B := (physical_bounds words).1
  have hPow : B < 2 ^ v := Nat.lt_size_self B
  have hV : 0 < v := by
    by_contra hn
    have hz : v = 0 := by omega
    rw [hz] at hPow
    norm_num at hPow
    omega
  have hFit : layout.FitsWords (2 ^ v) w :=
    Lax109476Proofs.RamTransfer.layout_fits hV hw
  obtain ⟨τ, hr, hOut, _⟩ := initial_run words
  have hr' := IMPWordBoundMonotone.Run.monoBound hPow.le hr
  obtain ⟨k, hk, hBig⟩ := hr'
  have hInput : ∀ z ∈ (inputWords words).length :: inputWords words, z < 2 ^ v := by
    intro z hz
    have hZ := entry_le_input_length words z (List.mem_append_left _ hz)
    have hL := (physical_bounds words).2.2
    exact (hZ.trans_lt hL).trans_le hPow.le
  obtain ⟨t, ht, hMachine⟩ := Lax808846Proofs.Simulation.compileProgram_runsTo
    hFit (Lax109476Proofs.RamAutomaticLayout.layout_ok framePair) hInput hBig
  refine ⟨t, ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hk) 1), ?_⟩
  simpa [program, hOut] using hMachine

theorem time_le_polynomial (words : Pair) :
    layout.const * frameCost words + 1 ≤
      timePolynomial.eval (bitSize (inputWords words)) := by
  have hCost := frameCost_le_length words
  have hLen := Lax759944Proofs.Encoding.length_le_bitSize (inputWords words)
  have hBound : frameCost words ≤ 500 * (bitSize (inputWords words) + 1) := by omega
  simpa [timePolynomial, eval_add, eval_mul, eval_C, eval_X, Nat.mul_assoc,
    Nat.mul_comm, Nat.mul_left_comm] using
    Nat.add_le_add_right (Nat.mul_le_mul_left layout.const hBound) 1

/-- The same finite private alphabet serves every source/assignment pair. -/
theorem finitePolytime : FinitePolytime
    (fun words : Pair => encode (inputWords words))
    (fun words : Pair => encode (outputWords words)) (id : Pair → Pair) := by
  apply FairDivision.Optimization.FiniteRamToTM.of_uniform_current_runs
    inputWords outputWords id program wordPolynomial timePolynomial
  intro words
  refine ⟨words_fit words, ?_⟩
  intro w hw
  obtain ⟨t, ht, hr⟩ := runsTo_atWidth words w ((width_le_polynomial words).trans hw)
  exact ⟨t, ht.trans (time_le_polynomial words), hr⟩

end StrongSpernerAnswerPairFrameTM2
end FairDivision.FE.Hardness
