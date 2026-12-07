import FairDivision.Markets.HyllandZeckhauser.CircuitAnswer.HardnessThresholdCircuitAnswerTotalRAM
import Lax109476Proofs.RationalArithmeticBounds
import Lax109476Proofs.RationalSizeBounds

/-!
# Concrete finite word bound for the total circuit-answer machine

The earlier total decoder theorem exposes the common rational height
and machine word bound. Here both are selected from the public answer
length and graph coordinate count. The resulting machine word width
has a linear binary-length bound. This is still an IMP+ family: the
uniform-program and `FPn` transfer remains a separate obligation.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitAnswerWordBound

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RationalArithmeticBounds
open Lax109476Proofs.RationalSizeBounds
open LiteralBitEmitterRAM CircuitAnswerTotalRAM

/-- One public rational height for every parsed answer coordinate and
the two fixed threshold constants. -/
def circuitAnswerHeight (bits : List Bool) : ℕ :=
  max (2 ^ (bits.length + 1)) 200

/-- One finite word bound for the parser's bit tracks, the coordinate
array indices, and both exact rational comparisons. -/
def circuitAnswerWordBound
    (N : ℕ) (bits : List Bool) : ℕ :=
  2 * (circuitAnswerHeight bits) ^ 2 + N + 64

private theorem lowerThreshold_height_200 :
    Height thresholdTolerance 200 := by
  norm_num [Height, thresholdTolerance]

private theorem upperThreshold_height_200 :
    Height ((1 : ℚ) - thresholdTolerance) 200 := by
  norm_num [Height, thresholdTolerance]

/-- All hypotheses of the total physical decoder hold for the concrete
word bound, with no per-answer arithmetic side conditions. -/
theorem circuitAnswerWordBound_conditions
    (N : ℕ) (bits : List Bool) :
    let M := circuitAnswerHeight bits
    let B := circuitAnswerWordBound N bits
    2 ^ (bits.length + 1) < B ∧
    2 ^ (bits.length + 1) ≤ M ∧
    N < B ∧
    2 * M ^ 2 + 3 < B ∧
    Height thresholdTolerance M ∧
    Height ((1 : ℚ) - thresholdTolerance) M := by
  dsimp only
  let M := circuitAnswerHeight bits
  let B := circuitAnswerWordBound N bits
  have hpower : 2 ^ (bits.length + 1) ≤ M := by
    simp [M, circuitAnswerHeight]
  have hstatic : 200 ≤ M := by
    simp [M, circuitAnswerHeight]
  have hM : 1 ≤ M := by omega
  have hB : 2 * M ^ 2 + 3 < B := by
    change 2 * M ^ 2 + 3 < 2 * M ^ 2 + N + 64
    omega
  have hN : N < B := by
    dsimp [B, circuitAnswerWordBound]
    omega
  have hparser : 2 ^ (bits.length + 1) < B := by
    dsimp [B, circuitAnswerWordBound]
    nlinarith
  exact ⟨hparser, hpower, hN, hB,
    height_mono _ lowerThreshold_height_200 hstatic,
    height_mono _ upperThreshold_height_200 hstatic⟩

/-- No rational-height or finite-word premise remains in the physical
all-word decoder at the selected public word bound. -/
theorem totalCircuitAnswerRAM_bounded_spec
    {n gates : ℕ} (C : PureCircuit n gates)
    (bits : List Bool) :
    let B := circuitAnswerWordBound
      (n + gates * 4) bits
    Spec B
      (fun σ =>
        Represents "circuit.coord"
          (List.replicate (n + gates * 4) 0) σ ∧
        Value "threshold.kappa" thresholdTolerance σ ∧
        Value "threshold.upper" (1 - thresholdTolerance) σ ∧
        σ.vars "circuit.count" = n ∧
        σ.inp = bitWords bits ∧
        σ.vars "input.remaining" =
          (bitWords bits).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      (totalCircuitAnswerRAM n gates)
      (fun σ τ =>
        τ.out = σ.out ++ bitWords
          (thresholdToPureCircuitAnswerWord
            (pureCircuitBits C, bits)))
      ((200 * bits.length +
          300 * (n + gates * 4) + 5) +
        (161 * n + 26)) := by
  let M := circuitAnswerHeight bits
  let B := circuitAnswerWordBound
    (n + gates * 4) bits
  obtain ⟨hparser, hM, hN, hB, hκ, hupper⟩ :=
    circuitAnswerWordBound_conditions
      (n + gates * 4) bits
  exact totalCircuitAnswerRAM_spec
    C B M bits hparser hM hN hB hκ hupper

private theorem size_max_le_add (a b : ℕ) :
    Nat.size (max a b) ≤ Nat.size a + Nat.size b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    omega
  · rw [max_eq_left h]
    omega

/-- The finite word bound uses only linearly many bits in the answer
length, plus the binary length of the public coordinate count. -/
theorem circuitAnswerWordBound_size_le
    (N : ℕ) (bits : List Bool) :
    Nat.size (circuitAnswerWordBound N bits) ≤
      2 * bits.length + Nat.size N + 50 := by
  let M := circuitAnswerHeight bits
  have hmax := size_max_le_add
    (2 ^ (bits.length + 1)) 200
  have hpow : Nat.size (2 ^ (bits.length + 1)) =
      bits.length + 2 := by
    rw [Nat.size_pow]
  have htwoHundred : Nat.size 200 = 8 := by decide
  have hMsize : M.size ≤ bits.length + 10 := by
    dsimp [M, circuitAnswerHeight]
    omega
  have hsq := size_pow_le M 2
  have hmul := size_mul_le 2 (M ^ 2)
  have hadd := size_add_le (2 * M ^ 2) N
  have hlast := size_add_le (2 * M ^ 2 + N) 64
  have htwo : Nat.size 2 = 2 := by decide
  have hsixtyFour : Nat.size 64 = 7 := by decide
  change Nat.size (2 * M ^ 2 + N + 64) ≤ 2 * bits.length + Nat.size N + 50
  omega

end CircuitAnswerWordBound
end FairDivision.FE.Hardness
