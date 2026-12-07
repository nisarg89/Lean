import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerInitialCorrectedLabelRAM
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPaperSourceSize
import Mathlib.Tactic

/-!
# Polynomial runtime for constructing the physical corrected-label bank

The accounting includes public source parsing, the standalone threshold
and decoder tables, the decoder-output lookup map, every coordinate
copy, the original label table, and every boundary correction gate.
The bound is for the actual fixed commands, including their counted
loops, and is expressed in the unary public word length.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerPhysicalLabelPolynomial

open StrongSpernerInitialSourceRAM
open StrongSpernerInitialCorrectedLabelRAM
open StrongSpernerThresholdDecoderScalarHandoffRAM
open StrongSpernerPaperSourceSize
open StrongSpernerUnaryInputCodec

/-- A deliberately loose cubic covers all exact table-loop costs. -/
theorem decoderAndCorrectedLabelCost_le_cubic
    (N M gates : ℕ) :
    decoderAndCorrectedLabelCost N M gates ≤
      100000 * (N + M + gates + 2) ^ 3 := by
  let T := N + M + gates + 2
  let D := unaryDecoderGates M
  have hT : 1 ≤ T := by dsimp [T]; omega
  have hN : N ≤ T := by dsimp [T]; omega
  have hM : M ≤ T := by dsimp [T]; omega
  have hM1 : M + 1 ≤ T := by dsimp [T]; omega
  have hg : gates ≤ T := by dsimp [T]; omega
  have hsize : Nat.size M ≤ T := by
    have h := Lax109476Proofs.RationalSizeBounds.size_le_self M
    omega
  have hMsquare : (M + 1) ^ 2 ≤ T ^ 2 :=
    Nat.pow_le_pow_left hM1 2
  have hD : D ≤ 10 * T ^ 2 := by
    have h := unaryDecoderGates_le M
    dsimp [D]
    omega
  have hThreshold : unaryDecoderThresholdGates M ≤ D := by
    dsimp [D, unaryDecoderGates]
    omega
  have hSizeProduct : (M + 1) * Nat.size M ≤ T ^ 2 := by
    have h := Nat.mul_le_mul hM1 hsize
    nlinarith
  have hSizeCoordinate : Nat.size M * N ≤ T ^ 2 := by
    have h := Nat.mul_le_mul hsize hN
    nlinarith
  have hDecoderCoordinate : D * N ≤ 10 * T ^ 3 := by
    have h := Nat.mul_le_mul hD hN
    nlinarith
  have hT2 : T ≤ T ^ 2 := by nlinarith
  have hT3 : T ^ 2 ≤ T ^ 3 := by
    have h := Nat.mul_le_mul_left (T ^ 2) hT
    simpa [pow_succ] using h
  dsimp [decoderAndCorrectedLabelCost,
    physicalDecoderCost, thresholdPassCost, decoderPassCost]
  change _ ≤ 100000 * T ^ 3
  nlinarith

/-- Cost of the complete initialized public parser and physical
corrected-label writer, including the original source word. -/
def correctedLabelInputPolynomial (L : ℕ) : ℕ :=
  2000 * (L + 1) ^ 2 + 100000 * (L + 1) ^ 3

theorem initializedCorrectedLabelCost_le_inputPolynomial
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) :
    initialSourceReadCost C + decoderAndCorrectedLabelCost N M gates ≤
      correctedLabelInputPolynomial
        (strongSpernerCircuitBits C).length := by
  let L := (strongSpernerCircuitBits C).length
  have hread : initialSourceReadCost C ≤ 2000 * (L + 1) ^ 2 :=
    initialSourceReadCost_le_inputPolynomial C
  have hwrite := decoderAndCorrectedLabelCost_le_cubic N M gates
  have hd := dimensions_le_word_length C
  have hsum : N + M + gates + 2 ≤ L + 1 := by omega
  have hpow := Nat.pow_le_pow_left hsum 3
  have hwrite' : decoderAndCorrectedLabelCost N M gates ≤
      100000 * (L + 1) ^ 3 :=
    hwrite.trans (Nat.mul_le_mul_left 100000 hpow)
  exact Nat.add_le_add hread hwrite'

end StrongSpernerPhysicalLabelPolynomial
end FairDivision.FE.Hardness
