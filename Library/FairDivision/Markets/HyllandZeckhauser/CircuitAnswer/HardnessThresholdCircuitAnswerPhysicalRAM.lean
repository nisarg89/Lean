import FairDivision.Markets.HyllandZeckhauser.CircuitAnswer.HardnessThresholdCircuitAnswerSetupRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitAnswer.HardnessThresholdCircuitAnswerWordBound
import FairDivision.Markets.HyllandZeckhauser.Encoding.Trace.HardnessHZAnswerInitRAM

/-!
# Physical all-word threshold-to-Pure-Circuit answer machine

The machine starts with zeroed rational arrays and a length-prefixed
Boolean answer tape. It initializes the canonical zero coordinates and
two fixed threshold constants, then runs the guarded parser and the
original-wire classifier. Its output is exactly the public total answer
map on every Boolean word, including malformed records.

This is an IMP+ program family. It does not by itself prove a uniform
TM2 or `FPn` certificate: the guarded entry reader is count-unrolled.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitAnswerPhysicalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RationalArithmeticBounds
open LiteralBitEmitterRAM
open CircuitAnswerSetupRAM CircuitAnswerTotalRAM
open CircuitAnswerWordBound

/-- The complete physical program, including the length-header and
canonical rational-memory initialization. -/
def physicalCircuitAnswerRAM (n gates : ℕ) : Com :=
  .seq (initializeCircuitAnswerDecoder n gates)
    (totalCircuitAnswerRAM n gates)

/-- The concrete word bound also fits the two fixed rational literals
written during physical setup. -/
theorem setupConstants_fit_wordBound
    (N : ℕ) (bits : List Bool) :
    let B := circuitAnswerWordBound N bits
    thresholdTolerance.num.natAbs < B ∧
    thresholdTolerance.den < B ∧
    (((1 : ℚ) - thresholdTolerance).num.natAbs) < B ∧
    ((1 : ℚ) - thresholdTolerance).den < B := by
  let M := circuitAnswerHeight bits
  let B := circuitAnswerWordBound N bits
  obtain ⟨_, _, _, hB, hκ, hupper⟩ :=
    circuitAnswerWordBound_conditions N bits
  have hM : 1 ≤ M := by
    dsimp [M, circuitAnswerHeight]
    omega
  have hMlt : M < B := by
    have hquad : M ≤ 2 * M ^ 2 + 3 := by
      nlinarith
    exact lt_of_le_of_lt hquad hB
  exact ⟨lt_of_le_of_lt hκ.1 hMlt,
    lt_of_le_of_lt hκ.2 hMlt,
    lt_of_le_of_lt hupper.1 hMlt,
    lt_of_le_of_lt hupper.2 hMlt⟩

/-- Exact all-word physical postcondition, starting with the memory
and framed input tape expected of a fresh IMP+ environment. -/
theorem physicalCircuitAnswerRAM_spec
    {n gates : ℕ} (C : PureCircuit n gates)
    (bits : List Bool) :
    let N := n + gates * 4
    let B := circuitAnswerWordBound N bits
    Spec B
      (fun σ =>
        σ.arrs "circuit.coord.s" = List.replicate N 0 ∧
        σ.arrs "circuit.coord.n" = List.replicate N 0 ∧
        σ.arrs "circuit.coord.d" = List.replicate N 0 ∧
        σ.inp = bits.length :: bitWords bits ∧
        σ.InpBounded B)
      (physicalCircuitAnswerRAM n gates)
      (fun σ τ =>
        τ.out = σ.out ++ bitWords
          (thresholdToPureCircuitAnswerWord
            (pureCircuitBits C, bits)))
      ((11 * N + 25) +
        ((200 * bits.length + 300 * N + 5) +
          (161 * n + 26))) := by
  let N := n + gates * 4
  let B := circuitAnswerWordBound N bits
  obtain ⟨hparser, _, hN, _, _, _⟩ :=
    circuitAnswerWordBound_conditions N bits
  have hsmall : 1 < B := by omega
  obtain ⟨hκN, hκD, hupperN, hupperD⟩ :=
    setupConstants_fit_wordBound N bits
  dsimp only
  intro σ hpre
  obtain ⟨υ, hsetup, hrep, _, hκ, hupper,
    hcount, hinp, hremaining, hvalid, hbounded, hout⟩ :=
    initializeCircuitAnswerDecoder_spec
      B n gates bits hsmall hN hκN hκD
      hupperN hupperD σ hpre
  obtain ⟨τ, hdecode, hdecoded⟩ :=
    totalCircuitAnswerRAM_bounded_spec C bits υ
      ⟨hrep, hκ, hupper, hcount, hinp,
        hremaining, hvalid, hbounded⟩
  refine ⟨τ, ?_, ?_⟩
  · simpa [physicalCircuitAnswerRAM, N] using
      hsetup.seq hdecode
  · simpa only [hout] using hdecoded

/-- A fresh IMP+ machine has precisely the zero coordinate tracks
required by physical initialization. -/
theorem initEnv_coordinate_pre
    (N : ℕ) (bits : List Bool)
    (ext : String → ℕ)
    (hs : ext "circuit.coord.s" = N)
    (hn : ext "circuit.coord.n" = N)
    (hd : ext "circuit.coord.d" = N) :
    let σ := initEnv ext (bits.length :: bitWords bits)
    σ.arrs "circuit.coord.s" = List.replicate N 0 ∧
    σ.arrs "circuit.coord.n" = List.replicate N 0 ∧
    σ.arrs "circuit.coord.d" = List.replicate N 0 ∧
    σ.inp = bits.length :: bitWords bits := by
  simp [initEnv, hs, hn, hd]

/-- The physical answer program has the exact public output from an
ordinary zero-memory, length-prefixed input, for every Boolean word. -/
theorem physicalCircuitAnswerRAM_from_initEnv
    {n gates : ℕ} (C : PureCircuit n gates)
    (bits : List Bool) (ext : String → ℕ)
    (hs : ext "circuit.coord.s" = n + gates * 4)
    (hn : ext "circuit.coord.n" = n + gates * 4)
    (hd : ext "circuit.coord.d" = n + gates * 4) :
    let N := n + gates * 4
    let B := circuitAnswerWordBound N bits
    ∃ τ,
      Run B (physicalCircuitAnswerRAM n gates)
        (initEnv ext (bits.length :: bitWords bits)) τ
        ((11 * N + 25) +
          ((200 * bits.length + 300 * N + 5) +
            (161 * n + 26))) ∧
      τ.out = bitWords
        (thresholdToPureCircuitAnswerWord
          (pureCircuitBits C, bits)) := by
  let N := n + gates * 4
  let B := circuitAnswerWordBound N bits
  let σ := initEnv ext (bits.length :: bitWords bits)
  obtain ⟨hparser, _, _, _, _, _⟩ :=
    circuitAnswerWordBound_conditions N bits
  have hsmall : 1 < B := by omega
  have hlen : bits.length < B := by
    have hpow : bits.length < 2 ^ (bits.length + 1) := by
      exact (Nat.lt_two_pow_self (n := _)).trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    exact hpow.trans hparser
  have hpre := initEnv_coordinate_pre N bits ext hs hn hd
  have hinput := HZAnswerInitRAM.initEnv_boolean_input_bounded
    B bits ext hsmall hlen
  obtain ⟨τ, hrun, hout⟩ :=
    physicalCircuitAnswerRAM_spec C bits σ
      ⟨hpre.1, hpre.2.1, hpre.2.2.1,
        hpre.2.2.2, hinput⟩
  refine ⟨τ, hrun, ?_⟩
  simpa [σ, initEnv] using hout

end CircuitAnswerPhysicalRAM
end FairDivision.FE.Hardness

namespace FairDivision.FE.Hardness.CircuitAnswerCanonicalTM2

open LiteralBitEmitterRAM

/-- A typed answer job carries the source circuit that gives meaning to
its original-wire and coordinate counts. The physical machine receives
only those counts and the Boolean threshold answer. -/
structure Job where
  n : ℕ
  gates : ℕ
  circuit : PureCircuit n gates
  bits : List Bool

/-- The exact logical numeric tape consumed by the fixed decoder. -/
def inputWords (j : Job) : List ℕ :=
  j.n :: (j.n + j.gates * 4) :: bitWords j.bits

/-- The decoder's semantic output on a typed canonical job. -/
def outputWords (j : Job) : List ℕ :=
  bitWords (thresholdToPureCircuitAnswerWord
    (pureCircuitBits j.circuit, j.bits))

/-- The same concrete machine, with the semantic codomain exposed as a
Boolean answer word. Its output alphabet spelling remains the pinned
self-delimiting natural-word encoding of the emitted zero/one words. -/
def answerBits (j : Job) : List Bool :=
  thresholdToPureCircuitAnswerWord
    (pureCircuitBits j.circuit, j.bits)

/-- The machine input omits the circuit's gate table. This is sound:
for a canonical circuit word, the second answer stage uses only the
original-wire and coordinate counts, which are on that input tape. -/
theorem answerBits_independent_of_circuit
    {n gates : ℕ} (C D : PureCircuit n gates)
    (bits : List Bool) :
    thresholdToPureCircuitAnswerWord
        (pureCircuitBits C, bits) =
      thresholdToPureCircuitAnswerWord
        (pureCircuitBits D, bits) := by
  simp only [thresholdToPureCircuitAnswerWord,
    decodePureCircuitWord_roundtrip]

end FairDivision.FE.Hardness.CircuitAnswerCanonicalTM2
