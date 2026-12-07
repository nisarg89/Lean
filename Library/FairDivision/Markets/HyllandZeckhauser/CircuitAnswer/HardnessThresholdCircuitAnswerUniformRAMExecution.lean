import FairDivision.Markets.HyllandZeckhauser.CircuitAnswer.HardnessThresholdCircuitAnswerUniformGuardRAM
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessIMPWordBoundMonotone
import Lax109476Proofs.RamTransfer
import Lax109476Proofs.RamAutomaticLayout

/-!
# Compiled word-RAM execution of the fixed FE answer decoder

For a canonical numeric metadata tape and any Boolean threshold answer,
the single fixed guarded IMP+ command compiles to one pinned word-RAM
program. The concrete value bound is widened to a power of two by a
proved monotonicity lemma; the automatic layout supplies every memory
address. This is an actual machine-run theorem on canonical tapes. A
total all-numeric-input run remains necessary before invoking the
published total `RamPolytime`-to-TM2 theorem.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitAnswerUniformRAMExecution

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax808846Proofs.Compile
open Lax759944.BinaryWordEncoding
open LiteralBitEmitterRAM
open CircuitAnswerUniformGuardRAM
open CircuitAnswerWordBound

/-- The one automatic compiler layout for the guarded fixed answer
program. -/
def uniformAnswerLayout : Layout :=
  Lax109476Proofs.RamAutomaticLayout.layout
    guardedUniformCircuitAnswerCore

/-- Binary word width sufficient for the concrete arithmetic bound
and all arrays and temporary registers of the fixed layout. -/
def uniformAnswerRAMWidth
    (N : ℕ) (bits : List Bool) : ℕ :=
  Nat.size (circuitAnswerWordBound N bits) +
    Lax109476Proofs.RamTransfer.layoutAllowance
      uniformAnswerLayout

/-- The chosen width grows linearly in the answer length and binary
coordinate-count size, plus the fixed compiler-layout allowance. -/
theorem uniformAnswerRAMWidth_le
    (N : ℕ) (bits : List Bool) :
    uniformAnswerRAMWidth N bits ≤
      2 * bits.length + Nat.size N + 50 +
        Lax109476Proofs.RamTransfer.layoutAllowance
          uniformAnswerLayout := by
  unfold uniformAnswerRAMWidth
  have h := circuitAnswerWordBound_size_le N bits
  omega

/-- The one compiled word-RAM program executes on every canonical
metadata plus Boolean-answer tape and produces the exact semantic
Pure-Circuit assignment word. -/
theorem uniformCircuitAnswerRAM_runsTo
    {n gates : ℕ} (C : PureCircuit n gates)
    (bits : List Bool) :
    let N := n + gates * 4
    let x := n :: N :: bitWords bits
    let B := circuitAnswerWordBound N bits
    let w := uniformAnswerRAMWidth N bits
    ∃ t ≤ uniformAnswerLayout.const *
        (1000 * bits.length + 100) + 1,
      Lax808846.Ram.RunsTo w
        (compileProgram uniformAnswerLayout
          guardedUniformCircuitAnswerCore)
        (x.length :: x)
        (bitWords
          (thresholdToPureCircuitAnswerWord
            (pureCircuitBits C, bits))) t := by
  let N := n + gates * 4
  let x := n :: N :: bitWords bits
  let B := circuitAnswerWordBound N bits
  let W := Nat.size B
  let w := uniformAnswerRAMWidth N bits
  let ext : String → ℕ := fun a =>
    if a = "circuit.coord.s" ∨
       a = "circuit.coord.n" ∨
       a = "circuit.coord.d" then N else 0
  have hs : ext "circuit.coord.s" = N := by
    simp [ext]
  have hn : ext "circuit.coord.n" = N := by
    simp [ext]
  have hd : ext "circuit.coord.d" = N := by
    simp [ext]
  obtain ⟨τ, hrun, hout⟩ :=
    guardedUniformCircuitAnswerCore_from_initEnv
      C bits ext hs hn hd
  have hB : 1 < B := by
    obtain ⟨hparser, _, _, _, _, _⟩ :=
      circuitAnswerWordBound_conditions N bits
    omega
  have hpow : B < 2 ^ W := by
    dsimp [W]
    exact Nat.lt_size_self B
  have hW : 0 < W := by
    by_contra hzero
    have hz : W = 0 := by omega
    rw [hz] at hpow
    norm_num at hpow
    omega
  have hfit : uniformAnswerLayout.FitsWords
      (2 ^ W) w := by
    apply Lax109476Proofs.RamTransfer.layout_fits hW
    simp [w, uniformAnswerRAMWidth, W, B]
  have hinputB : ∀ u ∈ x.length :: x, u < B := by
    intro u hu
    have hlen : bits.length + 2 < B := by
      obtain ⟨hparser, _, _, _, _, _⟩ :=
        circuitAnswerWordBound_conditions N bits
      have hself : bits.length + 1 <
          2 ^ (bits.length + 1) :=
        Nat.lt_two_pow_self
      omega
    have hN : N < B := by
      exact (circuitAnswerWordBound_conditions
        N bits).2.2.1
    simp only [x, List.mem_cons] at hu
    rcases hu with rfl | rfl | rfl | hv
    · simpa [x, bitWords] using hlen
    · omega
    · exact hN
    · obtain ⟨b, _, rfl⟩ :=
        List.mem_map.mp hv
      cases b <;> simp [bitWord] <;> omega
  have hinputW : ∀ u ∈ x.length :: x,
      u < 2 ^ W := by
    intro u hu
    exact (hinputB u hu).trans_le hpow.le
  have hrunW : Run (2 ^ W)
      guardedUniformCircuitAnswerCore
      (initEnv ext (x.length :: x)) τ
      (1000 * bits.length + 100) := by
    have hphysical : x.length :: x =
        (bits.length + 2) ::
          n :: N :: bitWords bits := by
      simp [x, bitWords, Nat.add_comm,
        Nat.add_left_comm, Nat.add_assoc]
    rw [hphysical]
    exact IMPWordBoundMonotone.Run.monoBound
      hpow.le hrun
  obtain ⟨k, hk, hbs⟩ := hrunW
  obtain ⟨t, ht, hmachine⟩ :=
    Lax808846Proofs.Simulation.compileProgram_runsTo
      hfit
      (Lax109476Proofs.RamAutomaticLayout.layout_ok
        guardedUniformCircuitAnswerCore)
      hinputW hbs
  refine ⟨t, ?_, ?_⟩
  · exact ht.trans
      (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ hk) 1)
  · simpa [uniformAnswerLayout, hout, x, w, N] using hmachine

/-- The same fixed RAM program runs at *every* larger word width.
This is the monotonic-width form required by the finite TM2 simulator,
whose chosen width is a polynomial majorant of the input bit size. -/
theorem uniformCircuitAnswerRAM_runsTo_atWidth
    {n gates : ℕ} (C : PureCircuit n gates)
    (bits : List Bool) (w : ℕ)
    (hw : Nat.size (circuitAnswerWordBound
      (n + gates * 4) bits) +
      Lax109476Proofs.RamTransfer.layoutAllowance
        uniformAnswerLayout ≤ w) :
    let N := n + gates * 4
    let x := n :: N :: bitWords bits
    ∃ t ≤ uniformAnswerLayout.const *
        (1000 * bits.length + 100) + 1,
      Lax808846.Ram.RunsTo w
        (compileProgram uniformAnswerLayout
          guardedUniformCircuitAnswerCore)
        (x.length :: x)
        (bitWords
          (thresholdToPureCircuitAnswerWord
            (pureCircuitBits C, bits))) t := by
  let N := n + gates * 4
  let x := n :: N :: bitWords bits
  let B := circuitAnswerWordBound N bits
  let W := Nat.size B
  let ext : String → ℕ := fun a =>
    if a = "circuit.coord.s" ∨
       a = "circuit.coord.n" ∨
       a = "circuit.coord.d" then N else 0
  have hs : ext "circuit.coord.s" = N := by
    simp [ext]
  have hn : ext "circuit.coord.n" = N := by
    simp [ext]
  have hd : ext "circuit.coord.d" = N := by
    simp [ext]
  obtain ⟨τ, hrun, hout⟩ :=
    guardedUniformCircuitAnswerCore_from_initEnv
      C bits ext hs hn hd
  have hB : 1 < B := by
    obtain ⟨hparser, _, _, _, _, _⟩ :=
      circuitAnswerWordBound_conditions N bits
    omega
  have hpow : B < 2 ^ W := Nat.lt_size_self B
  have hW : 0 < W := by
    by_contra hz
    have hzero : W = 0 := by omega
    rw [hzero] at hpow
    norm_num at hpow
    omega
  have hfit : uniformAnswerLayout.FitsWords
      (2 ^ W) w :=
    Lax109476Proofs.RamTransfer.layout_fits
      hW hw
  have hinputB : ∀ u ∈ x.length :: x, u < B := by
    intro u hu
    obtain ⟨hparser, _, hN, _, _, _⟩ :=
      circuitAnswerWordBound_conditions N bits
    have hself : bits.length + 1 <
        2 ^ (bits.length + 1) := Nat.lt_two_pow_self
    have hlen : bits.length + 2 < B := by omega
    simp only [x, List.mem_cons] at hu
    rcases hu with rfl | rfl | rfl | hv
    · simpa [x, bitWords] using hlen
    · omega
    · exact hN
    · obtain ⟨b, _, rfl⟩ :=
        List.mem_map.mp hv
      cases b <;> simp [bitWord] <;> omega
  have hrunW : Run (2 ^ W)
      guardedUniformCircuitAnswerCore
      (initEnv ext (x.length :: x)) τ
      (1000 * bits.length + 100) := by
    have hphysical : x.length :: x =
        (bits.length + 2) ::
          n :: N :: bitWords bits := by
      simp [x, bitWords, Nat.add_comm,
        Nat.add_left_comm, Nat.add_assoc]
    rw [hphysical]
    exact IMPWordBoundMonotone.Run.monoBound
      hpow.le hrun
  obtain ⟨k, hk, hbs⟩ := hrunW
  obtain ⟨t, ht, hmachine⟩ :=
    Lax808846Proofs.Simulation.compileProgram_runsTo
      hfit
      (Lax109476Proofs.RamAutomaticLayout.layout_ok
        guardedUniformCircuitAnswerCore)
      (fun u hu =>
        (hinputB u hu).trans_le hpow.le)
      hbs
  refine ⟨t, ?_, ?_⟩
  · exact ht.trans
      (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ hk) 1)
  · simpa [uniformAnswerLayout, hout, x, N] using hmachine

end CircuitAnswerUniformRAMExecution
end FairDivision.FE.Hardness
