import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZPublicFrameSentinelNumericRAM
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessIMPWordBoundMonotone
import Lax109476Proofs.RamTransfer
import Lax109476Proofs.RamAutomaticLayout
import Mathlib.Tactic

/-!
# One compiled RAM program for public answer-frame conversion

The logical input is the public Boolean pair represented by natural
zero/one words. A single fixed IMP+ program removes its
self-delimiting source-length header and inserts the separator cell `2`
expected by the circuit/HZ producer. This module gives a
concrete compiled-RAM run on every *paired* input. No promise is placed
on source-circuit or HZ-answer contents.

The next finite TM2 source must lower this fixed RAM and account for
the pinned numeric-word `encode` alphabet.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZPublicFrameSentinelRAMExecution

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax808846Proofs.Compile
open LiteralBitEmitterRAM
open HZPublicFrameSentinelNumericRAM

/-- Physical numeric payload for the public paired Boolean input. -/
def inputWords (words : List Bool × List Bool) : List ℕ :=
  bitWords (offsetHZAnswerPairBits words)

/-- Exact payload required by the typed circuit/HZ graph producer. -/
def outputWords (words : List Bool × List Bool) : List ℕ :=
  bitWords words.1 ++
    (2 :: bitWords words.2)

/-- The program and compiler layout are independent of input lengths. -/
def frameLayout : Layout :=
  Lax109476Proofs.RamAutomaticLayout.layout
    publicFrameToSentinelNumericRAM

/-- The IMP+ value bound may be exponential in input length; its binary
width is linear, which is the resource measured by the TM2 simulator. -/
def physicalWordBound
    (words : List Bool × List Bool) : ℕ :=
  2 ^ ((inputWords words).length + 10)

/-- The source-length header occupies `2*size(length)+1` cells, hence
both the source count and the source count and answer count are bounded by the full
physical input length. -/
theorem inputWords_length
    (words : List Bool × List Bool) :
    (inputWords words).length =
      2 * Nat.size words.1.length + 1 +
        words.1.length + words.2.length := by
  rcases words with ⟨source, answer⟩
  simp [inputWords, offsetHZAnswerPairBits,
    pureFanoutAnswerPairBits, bitWords,
    FairDivision.FE.lengthPrefixedNatBits_length,
    List.length_append]
  omega

private theorem physicalWordBound_conditions
    (words : List Bool × List Bool) :
    let B := physicalWordBound words
    2 < B ∧
    2 ^ (Nat.size words.1.length + 1) < B ∧
    (inputWords words).length < B := by
  let L := (inputWords words).length
  let B := physicalWordBound words
  have hlength := inputWords_length words
  have hExp :
      Nat.size words.1.length + 1 < L + 10 := by
    dsimp [L]
    omega
  have hBinary :
      2 ^ (Nat.size words.1.length + 1) < B := by
    dsimp [B, physicalWordBound, L]
    exact Nat.pow_lt_pow_right (by decide) hExp
  have hLen : L < B := by
    change L < 2 ^ (L + 10)
    have hself : L + 10 < 2 ^ (L + 10) :=
      Nat.lt_two_pow_self
    omega
  have hTwo : 2 < B := by
    have hbase : (2 : ℕ) < 2 ^ 2 := by norm_num
    exact hbase.trans_le
      (Nat.pow_le_pow_right (by decide)
        (show 2 ≤ L + 10 by omega))
  exact ⟨hTwo, hBinary, hLen⟩

/-- The actual physical numeric input, including its outer RAM length
cell, satisfies the chosen finite word bound. -/
theorem initial_input_bounded
    (words : List Bool × List Bool)
    (ext : String → ℕ) :
    (initEnv ext
      ((inputWords words).length :: inputWords words)).InpBounded
        (physicalWordBound words) := by
  obtain ⟨hB, _, hlen⟩ :=
    physicalWordBound_conditions words
  intro u hu
  simp only [initEnv, List.mem_cons] at hu
  rcases hu with rfl | hv
  · exact hlen
  · dsimp [inputWords, bitWords] at hv
    obtain ⟨b, _, rfl⟩ :=
      List.mem_map.mp hv
    cases b <;> simp [bitWord] <;> omega

/-- The fixed program has a compiled RAM run at any binary word width
large enough for the physical values and the automatic layout. -/
theorem compiledFramePack_runsTo_atWidth
    (words : List Bool × List Bool)
    (w : ℕ)
    (hw :
      Nat.size (physicalWordBound words) +
        Lax109476Proofs.RamTransfer.layoutAllowance
          frameLayout ≤ w) :
    ∃ t ≤ frameLayout.const *
        (3 +
          (((100 * (Nat.size words.1.length + 1) + 14) +
            (44 * Nat.size words.1.length + 22)) +
            (11 * (words.1.length +
              words.2.length) + 22))) + 1,
      Lax808846.Ram.RunsTo w
        (compileProgram frameLayout
          publicFrameToSentinelNumericRAM)
        ((inputWords words).length ::
          inputWords words)
        (outputWords words) t := by
  let x := inputWords words
  let B := physicalWordBound words
  let W := Nat.size B
  let ext : String → ℕ := fun _ => 0
  obtain ⟨hB, hBinaryB, hInputB⟩ :=
    physicalWordBound_conditions words
  have hpow : B < 2 ^ W :=
    Nat.lt_size_self B
  have hW : 0 < W := by
    by_contra hz
    have hzero : W = 0 := by omega
    rw [hzero] at hpow
    norm_num at hpow
    omega
  have hfit : frameLayout.FitsWords
      (2 ^ W) w :=
    Lax109476Proofs.RamTransfer.layout_fits
      hW hw
  have hinputW :
      ∀ u ∈ x.length :: x,
        u < 2 ^ W := by
    intro u hu
    have hbound := initial_input_bounded words ext
    exact (hbound u
      (by simpa [x, initEnv] using hu)).trans_le
        hpow.le
  obtain ⟨τ, hrPhysical, hout,
    _⟩ :=
    (publicFrameToSentinelNumericRAM_spec
      B words.1 words.2 hB hBinaryB
      (by simpa [x, inputWords] using hInputB))
      (initEnv ext (x.length :: x))
      ⟨by simp [x, inputWords, initEnv],
        initial_input_bounded words ext⟩
  have hrW : Run (2 ^ W)
      publicFrameToSentinelNumericRAM
      (initEnv ext (x.length :: x)) τ
      (3 +
        (((100 * (Nat.size words.1.length + 1) + 14) +
          (44 * Nat.size words.1.length + 22)) +
          (11 * (words.1.length +
            words.2.length) + 22))) :=
    IMPWordBoundMonotone.Run.monoBound
      hpow.le hrPhysical
  obtain ⟨k, hk, hbs⟩ := hrW
  obtain ⟨t, ht, hmachine⟩ :=
    Lax808846Proofs.Simulation.compileProgram_runsTo
      hfit
      (Lax109476Proofs.RamAutomaticLayout.layout_ok
        publicFrameToSentinelNumericRAM)
      hinputW hbs
  refine ⟨t, ?_, ?_⟩
  · exact ht.trans
      (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ hk) 1)
  · simpa [frameLayout, x, initEnv,
      outputWords, hout] using hmachine

end HZPublicFrameSentinelRAMExecution
end FairDivision.FE.Hardness
