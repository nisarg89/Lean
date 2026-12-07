import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPhysicalSourceCost
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessIMPWordBoundMonotone
import ArithmeticPrograms.RAM.FiniteRamToTM
import Lax109476Proofs.RamAutomaticLayout
import Lax109476Proofs.RamTransfer
import Mathlib.Tactic

/-!
# A finite alphabet polynomial computer for the canonical paper source

This file compiles the single initialized source command and proves its
uniform native RAM contract at every sufficiently large word width.
The published RAM lowering and finite stack simulator then supply the
actual finite TM2 computer. Its domain consists of canonical positive
StrongSperner instances; the separate clocked wrapper totalizes arbitrary
input words.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerPhysicalSourceTM2

open Polynomial
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning Lax808846Proofs.Compile
open Lax759944.BinaryWordEncoding
open Lax759944.RamPolytime
open LiteralBitEmitterRAM
open StrongSpernerUnaryInputCodec
open StrongSpernerPaperSourceSize
open StrongSpernerPhysicalCapacityPolynomial
open StrongSpernerPhysicalSourceWordBounds
open StrongSpernerPhysicalSourceCost
open StrongSpernerInitialRestrictedWordRAM
open FairDivision.Optimization.FiniteTM2

/-- The source's mathematical promises, with its finite circuit data. -/
structure Job where
  N : ℕ
  M : ℕ
  gates : ℕ
  circuit : StrongSpernerCircuit N M gates
  positive : 0 < N
  side : 2 ≤ M

def inputWords (j : Job) : List ℕ :=
  bitWords (strongSpernerCircuitBits j.circuit)

def outputWords (j : Job) : List ℕ :=
  bitWords (strongSpernerRestrictedPaperSourceBits j.circuit j.positive j.side)

def inputEncoding (j : Job) : List Symbol := encode (inputWords j)
def outputEncoding (j : Job) : List Symbol := encode (outputWords j)

def layout : Layout :=
  Lax109476Proofs.RamAutomaticLayout.layout initializeProduceRestrictedPaperWord

def program : Lax808846.Ram.Program :=
  compileProgram layout initializeProduceRestrictedPaperWord

theorem layout_ok : Com.Ok layout initializeProduceRestrictedPaperWord :=
  Lax109476Proofs.RamAutomaticLayout.layout_ok initializeProduceRestrictedPaperWord

private noncomputable def copiesPolynomial : Polynomial ℕ := C 3 * X ^ 3
private noncomputable def decoderPolynomial : Polynomial ℕ := C 10 * (X + 1) ^ 2
private noncomputable def labelPolynomial : Polynomial ℕ := X * (decoderPolynomial + C 4) + X

private noncomputable def rawPolynomial : Polynomial ℕ :=
  C 11 + X ^ 2 * C 2 + X ^ 2 * copiesPolynomial +
    (copiesPolynomial * labelPolynomial) * C 9 +
    (X * copiesPolynomial ^ 3) * C 5

private noncomputable def banksPolynomial : Polynomial ℕ :=
  rawPolynomial + decoderPolynomial + labelPolynomial +
    copiesPolynomial * labelPolynomial + X ^ 2 + X + X +
    copiesPolynomial + copiesPolynomial * X ^ 2 + copiesPolynomial ^ 3 +
    (C 6 * (copiesPolynomial + 1) ^ 2 + C 2) + 1

/-- This polynomial is exactly the shared numerical size envelope. -/
noncomputable def sizePolynomial : Polynomial ℕ :=
  C 100 + X + copiesPolynomial + decoderPolynomial + rawPolynomial + banksPolynomial

theorem sizePolynomial_eval (L : ℕ) :
    sizePolynomial.eval L = sourceSizeEnvelope L := by
  simp [sizePolynomial, copiesPolynomial, decoderPolynomial, labelPolynomial,
    rawPolynomial, banksPolynomial, sourceSizeEnvelope, physicalBankPolynomial,
    rawGateBudget, paperCopyCount, eval_add, eval_mul, eval_pow, eval_X]
  ring

noncomputable def valuePolynomial : Polynomial ℕ := C 100000 * sizePolynomial ^ 3 + 1

theorem valuePolynomial_eval (L : ℕ) :
    valuePolynomial.eval L = sourceWordBound L := by
  simp [valuePolynomial, sourceWordBound, sizePolynomial_eval]

/-- Taking the numerical bound itself as a bit-width bound is generous
and avoids a logarithm in the released polynomial certificate. -/
noncomputable def wordPolynomial : Polynomial ℕ :=
  valuePolynomial + C (Lax109476Proofs.RamTransfer.layoutAllowance layout + 1)

noncomputable def timePolynomial : Polynomial ℕ :=
  C (layout.const * sourceTimeCoefficient) * sizePolynomial ^ 4 + 1

theorem sourceSizeEnvelope_mono {L M : ℕ} (h : L ≤ M) :
    sourceSizeEnvelope L ≤ sourceSizeEnvelope M := by
  simp only [sourceSizeEnvelope, physicalBankPolynomial, rawGateBudget, paperCopyCount]
  gcongr

theorem sourceWordBound_mono {L M : ℕ} (h : L ≤ M) :
    sourceWordBound L ≤ sourceWordBound M := by
  unfold sourceWordBound
  exact Nat.add_le_add_right
    (Nat.mul_le_mul_left 100000 (Nat.pow_le_pow_left (sourceSizeEnvelope_mono h) 3)) 1

theorem sourceWordBound_positive (L : ℕ) : 2 < sourceWordBound L := by
  have h : 100 ≤ sourceSizeEnvelope L := by
    dsimp [sourceSizeEnvelope]
    omega
  have hPow : 1 ≤ sourceSizeEnvelope L ^ 3 := by
    simpa only [one_pow] using Nat.pow_le_pow_left (show 1 ≤ sourceSizeEnvelope L by omega) 3
  dsimp [sourceWordBound]
  omega

theorem bitWords_entry {word : List Bool} {z : ℕ}
    (hz : z ∈ bitWords word) : z ≤ 1 := by
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hz
  cases b <;> simp [bitWord]

/-- The fixed initialized command has a proof of its exact
output, with all arithmetic hypotheses discharged by the public bound. -/
theorem initial_run (j : Job) :
    ∃ τ, Run (sourceWordBound (inputWords j).length)
        initializeProduceRestrictedPaperWord
        (initEnv (completeArrayCapacity j.circuit j.positive j.side)
          ((inputWords j).length :: inputWords j)) τ
        (initializedSourceCost j.circuit j.positive j.side) ∧
      τ.out = outputWords j := by
  obtain ⟨τ, hr, hout, _⟩ :=
    initialized_restricted_source_run j.circuit j.positive j.side
  refine ⟨τ, ?_, hout⟩
  simpa [inputWords, bitWords, initializedSourceCost] using hr

/-- One compiled native RAM program returns the exact paper source
word at every adequate width. The input-dependent array lengths only
allocate zero cells; every table value is produced by the program. -/
theorem runsTo_atWidth (j : Job) (w : ℕ)
    (hw : Nat.size (sourceWordBound (inputWords j).length) +
      Lax109476Proofs.RamTransfer.layoutAllowance layout ≤ w) :
    ∃ t ≤ layout.const * initializedSourceCost j.circuit j.positive j.side + 1,
      Lax808846.Ram.RunsTo w program
        ((inputWords j).length :: inputWords j) (outputWords j) t := by
  let B := sourceWordBound (inputWords j).length
  let v := Nat.size B
  have hB : 2 < B := sourceWordBound_positive _
  have hpow : B < 2 ^ v := Nat.lt_size_self B
  have hv : 0 < v := by
    by_contra hzero
    have hv0 : v = 0 := by omega
    rw [hv0] at hpow
    norm_num at hpow
    omega
  have hFit : layout.FitsWords (2 ^ v) w :=
    Lax109476Proofs.RamTransfer.layout_fits hv hw
  have hLength : (inputWords j).length + 2 < B := by
    have hh := (complete_word_bounds j.circuit j.positive j.side).2.1
    simpa [B, inputWords, bitWords] using hh
  have hInput : ∀ z ∈ (inputWords j).length :: inputWords j, z < B := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · omega
    · exact (bitWords_entry hz).trans_lt (by omega)
  obtain ⟨τ, hr, hout⟩ := initial_run j
  have hr' : Run (2 ^ v) initializeProduceRestrictedPaperWord
      (initEnv (completeArrayCapacity j.circuit j.positive j.side)
        ((inputWords j).length :: inputWords j)) τ
      (initializedSourceCost j.circuit j.positive j.side) :=
    IMPWordBoundMonotone.Run.monoBound hpow.le hr
  obtain ⟨k, hk, hBig⟩ := hr'
  obtain ⟨t, ht, hMachine⟩ :=
    Lax808846Proofs.Simulation.compileProgram_runsTo hFit layout_ok
      (fun z hz => (hInput z hz).trans_le hpow.le) hBig
  refine ⟨t, ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hk) 1), ?_⟩
  simpa [program, hout] using hMachine

/-- The exact compiled source execution is bounded by the explicit
polynomial evaluated at the encoded logical input length. -/
theorem source_time_le_polynomial (j : Job) :
    layout.const * initializedSourceCost j.circuit j.positive j.side + 1 ≤
      timePolynomial.eval (bitSize (inputWords j)) := by
  have ht := initializedSourceCost_le_sizeEnvelope j.circuit j.positive j.side
  have hLength : (strongSpernerCircuitBits j.circuit).length ≤
      bitSize (inputWords j) := by
    simpa [inputWords, bitWords] using
      Lax759944Proofs.Encoding.length_le_bitSize (inputWords j)
  have hP := sourceSizeEnvelope_mono hLength
  have hCost : initializedSourceCost j.circuit j.positive j.side ≤
      sourceTimeCoefficient * (sourceSizeEnvelope (bitSize (inputWords j))) ^ 4 :=
    ht.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP 4))
  simpa [timePolynomial, sizePolynomial_eval, eval_add, eval_mul, eval_pow, eval_C,
    Nat.mul_assoc] using
    Nat.add_le_add_right (Nat.mul_le_mul_left layout.const hCost) 1

/-- The word polynomial covers both layout addresses and the bounded
IMP+ word size at every sufficiently large simulation width. -/
theorem required_width_le_polynomial (j : Job) :
    Nat.size (sourceWordBound (inputWords j).length) +
      Lax109476Proofs.RamTransfer.layoutAllowance layout ≤
        wordPolynomial.eval (bitSize (inputWords j)) := by
  have hsize := Lax109476Proofs.RationalSizeBounds.size_le_self
    (sourceWordBound (inputWords j).length)
  have hL := Lax759944Proofs.Encoding.length_le_bitSize (inputWords j)
  have hB := sourceWordBound_mono hL
  simp only [wordPolynomial, eval_add, eval_C, valuePolynomial_eval]
  omega

/-- The exact finite input/output word values fit at the declared
polynomial width; all payload cells are literal Boolean words. -/
theorem words_fit (j : Job) :
    FitsInWords (wordPolynomial.eval (bitSize (inputWords j)))
      (((inputWords j).length :: inputWords j) ++ outputWords j) := by
  let W := wordPolynomial.eval (bitSize (inputWords j))
  have hL := Lax759944Proofs.Encoding.length_le_bitSize (inputWords j)
  have hWord : sourceWordBound (inputWords j).length ≤ W := by
    have hh := sourceWordBound_mono hL
    simp only [W, wordPolynomial, eval_add, eval_C, valuePolynomial_eval]
    omega
  have hB : 2 < sourceWordBound (inputWords j).length := sourceWordBound_positive _
  have hLen : (inputWords j).length < sourceWordBound (inputWords j).length := by
    have hh := (complete_word_bounds j.circuit j.positive j.side).2.1
    simpa [inputWords, bitWords] using (show
      (strongSpernerCircuitBits j.circuit).length <
        sourceWordBound (strongSpernerCircuitBits j.circuit).length by omega)
  intro z hz
  have hzW : z ≤ W := by
    rcases List.mem_append.mp hz with hz | hz
    · rcases List.mem_cons.mp hz with rfl | hz
      · omega
      · have hh := bitWords_entry hz; omega
    · have hh := bitWords_entry (show z ∈ bitWords _ from hz); omega
  exact hzW.trans_lt (Nat.lt_two_pow_self (n := W))

/-- A concrete finite alphabet polynomial-time TM2 computer for the
whole manuscript source construction on canonical promised inputs. -/
theorem finitePolytime : FinitePolytime inputEncoding outputEncoding (id : Job → Job) := by
  apply FairDivision.Optimization.FiniteRamToTM.of_uniform_current_runs
    inputWords outputWords id program wordPolynomial timePolynomial
  intro j
  refine ⟨words_fit j, ?_⟩
  intro w hw
  obtain ⟨t, ht, hr⟩ := runsTo_atWidth j w
    ((required_width_le_polynomial j).trans hw)
  exact ⟨t, ht.trans (source_time_le_polynomial j), hr⟩

end StrongSpernerPhysicalSourceTM2
end FairDivision.FE.Hardness
