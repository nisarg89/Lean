import FairDivision.Markets.HyllandZeckhauser.CircuitAnswer.HardnessThresholdCircuitAnswerUniformSetupRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitAnswer.HardnessThresholdCircuitAnswerUniformTotalRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitAnswer.HardnessThresholdCircuitAnswerPhysicalRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitAnswer.HardnessThresholdCircuitAnswerWordBound
import Lax109476Proofs.RamAutomaticLayout

/-!
# One fixed physical circuit-answer core program

The input tape carries two numeric metadata words, `n` and
`N = n + 4*gates`, followed by the Boolean threshold-answer stream.
The program text reads those words, initializes dynamic rational
storage, runs the fixed guarded coordinate loop, and emits the
Pure-Circuit answer. The theorem below identifies its exact output on
canonical metadata and arbitrary Boolean threshold-answer words. It
still needs a guard for arbitrary malformed numeric metadata before a
total RAM-to-TM polynomial-time theorem can be asserted.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitAnswerUniformCoreRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RationalArithmeticBounds
open LiteralBitEmitterRAM
open CircuitAnswerUniformMetadataRAM
open CircuitAnswerUniformSetupRAM
open CircuitAnswerUniformTotalRAM
open CircuitAnswerWordBound

/-- One closed IMP+ command for every source circuit and answer length. -/
def uniformCircuitAnswerCore : Com :=
  .seq readCircuitAnswerMetadata
    (.seq initializeUniformCircuitAnswerStorage
      uniformTotalCircuitAnswerRAM)

/-- The automatic compiler layout for the actual fixed answer core. -/
def uniformCircuitAnswerCoreLayout :
    Lax808846Proofs.Compile.Layout :=
  Lax109476Proofs.RamAutomaticLayout.layout
    uniformCircuitAnswerCore

/-- The fixed answer core satisfies the pinned compiler's syntactic
allocation condition. -/
theorem uniformCircuitAnswerCore_layout_ok :
    Lax808846Proofs.Compile.Com.Ok uniformCircuitAnswerCoreLayout
      uniformCircuitAnswerCore := by
  exact Lax109476Proofs.RamAutomaticLayout.layout_ok
    uniformCircuitAnswerCore

/-- Exact all-word output on canonical numeric metadata and any Boolean
threshold answer. The program text contains no circuit-size parameter. -/
theorem uniformCircuitAnswerCore_spec
    {n gates : ℕ} (C : PureCircuit n gates)
    (bits : List Bool) :
    let N := n + gates * 4
    let B := circuitAnswerWordBound N bits
    Spec B
      (fun σ =>
        σ.arrs "circuit.coord.s" =
          List.replicate N 0 ∧
        σ.arrs "circuit.coord.n" =
          List.replicate N 0 ∧
        σ.arrs "circuit.coord.d" =
          List.replicate N 0 ∧
        σ.inp = (bits.length + 2) ::
          n :: N :: bitWords bits ∧
        σ.InpBounded B)
      uniformCircuitAnswerCore
      (fun σ τ =>
        τ.out = σ.out ++ bitWords
          (thresholdToPureCircuitAnswerWord
            (pureCircuitBits C, bits)))
      (21 + (11 * N + 18) +
        ((250 * bits.length + 300 * N + 12) +
          (161 * n + 26))) := by
  let N := n + gates * 4
  let B := circuitAnswerWordBound N bits
  obtain ⟨hparser, hM, hN, hRational,
    hκ, hupper⟩ :=
    circuitAnswerWordBound_conditions N bits
  obtain ⟨hκN, hκD, hupperN, hupperD⟩ :=
    CircuitAnswerPhysicalRAM.setupConstants_fit_wordBound
      N bits
  have hsmall : 1 < B := by omega
  have hlen : bits.length + 2 < B := by
    have hself : bits.length + 1 <
        2 ^ (bits.length + 1) :=
      Nat.lt_two_pow_self
    omega
  dsimp only
  intro σ ⟨hs, hn, hd, hinp, hbounded⟩
  obtain ⟨υ, hmeta, hcountυ,
    hcoordCountυ, hinpυ, hremainingυ,
    hvalidυ, hboundedυ, houtυ⟩ :=
    readCircuitAnswerMetadata_spec
      B n N bits hsmall hlen σ
      ⟨hinp, hbounded⟩
  have hsυ : υ.arrs "circuit.coord.s" =
      List.replicate N 0 := by
    rw [hmeta.frame_arr "circuit.coord.s"
      (by decide)]
    exact hs
  have hnυ : υ.arrs "circuit.coord.n" =
      List.replicate N 0 := by
    rw [hmeta.frame_arr "circuit.coord.n"
      (by decide)]
    exact hn
  have hdυ : υ.arrs "circuit.coord.d" =
      List.replicate N 0 := by
    rw [hmeta.frame_arr "circuit.coord.d"
      (by decide)]
    exact hd
  obtain ⟨θ, hsetup, hrepθ,
    hcoordCountθ, hcountθ,
    hκθ, hupperθ, hinpθ,
    hremainingθ, hvalidθ,
    hboundedθ, houtθ⟩ :=
    initializeUniformCircuitAnswerStorage_spec
      B n N bits hsmall hN
      hκN hκD hupperN hupperD υ
      ⟨hsυ, hnυ, hdυ, hcoordCountυ,
        hcountυ, hinpυ, hremainingυ,
        hvalidυ, hboundedυ⟩
  obtain ⟨τ, hdecode, hdecoded⟩ :=
    uniformTotalCircuitAnswerRAM_spec
      C B (circuitAnswerHeight bits) bits
      hparser hM hN hRational hκ hupper
      θ ⟨hrepθ, hcoordCountθ,
        hκθ, hupperθ, hcountθ,
        hinpθ, hremainingθ,
        hvalidθ, hboundedθ⟩
  refine ⟨τ, ?_, ?_⟩
  · simpa [uniformCircuitAnswerCore, N, Nat.add_assoc]
      using hmeta.seq (hsetup.seq hdecode)
  · simpa only [houtθ, houtυ] using hdecoded

/-- The fixed body after metadata has passed the physical guard. -/
def uniformCircuitAnswerBody : Com :=
  .seq initializeUniformCircuitAnswerStorage
    uniformTotalCircuitAnswerRAM

/-- Exact body contract with both dimension registers already loaded.
This is the contract used by the short-record guard, which bypasses
this body when `N` exceeds the available payload length. -/
theorem uniformCircuitAnswerBody_spec
    {n gates : ℕ} (C : PureCircuit n gates)
    (bits : List Bool) :
    let N := n + gates * 4
    let B := circuitAnswerWordBound N bits
    Spec B
      (fun σ =>
        σ.arrs "circuit.coord.s" =
          List.replicate N 0 ∧
        σ.arrs "circuit.coord.n" =
          List.replicate N 0 ∧
        σ.arrs "circuit.coord.d" =
          List.replicate N 0 ∧
        σ.vars "circuit.coord.count" = N ∧
        σ.vars "circuit.count" = n ∧
        σ.inp = bitWords bits ∧
        σ.vars "input.remaining" =
          (bitWords bits).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      uniformCircuitAnswerBody
      (fun σ τ =>
        τ.out = σ.out ++ bitWords
          (thresholdToPureCircuitAnswerWord
            (pureCircuitBits C, bits)))
      ((11 * N + 18) +
        ((250 * bits.length + 300 * N + 12) +
          (161 * n + 26))) := by
  let N := n + gates * 4
  let B := circuitAnswerWordBound N bits
  obtain ⟨hparser, hM, hN, hRational,
    hκ, hupper⟩ :=
    circuitAnswerWordBound_conditions N bits
  obtain ⟨hκN, hκD, hupperN, hupperD⟩ :=
    CircuitAnswerPhysicalRAM.setupConstants_fit_wordBound
      N bits
  have hsmall : 1 < B := by omega
  dsimp only
  intro σ ⟨hs, hn, hd, hcoordCount,
    hcount, hinp, hremaining, hvalid,
    hbounded⟩
  obtain ⟨υ, hsetup, hrep,
    hcoordCountυ, hcountυ,
    hκυ, hupperυ, hinpυ,
    hremainingυ, hvalidυ,
    hboundedυ, houtυ⟩ :=
    initializeUniformCircuitAnswerStorage_spec
      B n N bits hsmall hN
      hκN hκD hupperN hupperD σ
      ⟨hs, hn, hd, hcoordCount,
        hcount, hinp, hremaining,
        hvalid, hbounded⟩
  obtain ⟨τ, hdecode, hdecoded⟩ :=
    uniformTotalCircuitAnswerRAM_spec
      C B (circuitAnswerHeight bits) bits
      hparser hM hN hRational hκ hupper
      υ ⟨hrep, hcoordCountυ,
        hκυ, hupperυ, hcountυ,
        hinpυ, hremainingυ,
        hvalidυ, hboundedυ⟩
  refine ⟨τ, ?_, ?_⟩
  · simpa [uniformCircuitAnswerBody, N]
      using hsetup.seq hdecode
  · simpa only [houtυ] using hdecoded

end CircuitAnswerUniformCoreRAM
end FairDivision.FE.Hardness
