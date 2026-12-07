import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPhysicalScalarPipelineRAM
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryInputSize
import Mathlib.Tactic

/-!
# Polynomial cost of physical scalar and sorting-schedule preparation

The source command computes its dimensions, copy count, bit lengths,
label counts, and actual bitonic comparator schedule.  The schedule
stack is expanded by the fixed program rather than supplied as input.
This file bounds that entire preparation cost, including the stack
interpreter, by a polynomial in the unary public input length.

This is
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerPhysicalScalarPolynomial

open StrongSpernerPhysicalScalarPipelineRAM
open StrongSpernerBitonicTaskFuel
open StrongSpernerUnaryInputCodec

/-- A ceiling logarithm costs at most the numerical unary size. -/
theorem clog_two_le_successor (K : ℕ) :
    Nat.clog 2 K ≤ K + 1 := by
  have hpow : K ≤ 2 ^ K := by
    have h := Nat.mul_le_pow (by decide : (2 : ℕ) ≠ 1) K
    omega
  have h := Nat.clog_le_of_le_pow hpow
  omega

/-- A cubic parameter polynomial pays for the physical task stack,
all comparator-schedule writes, and the scalar count calculations. -/
def scalarParameterPolynomial (N M : ℕ) : ℕ :=
  10000 * (paperCopyCount N M + M + 2) ^ 3

theorem scalarSetupCost_le_parameterPolynomial (N M : ℕ) :
    scalarSetupCost N M ≤ scalarParameterPolynomial N M := by
  let K := paperCopyCount N M
  let T := K + M + 2
  have hT : 1 ≤ T := by dsimp [T]; omega
  have hsize : Nat.size M ≤ T := by
    have h := Lax109476Proofs.RationalSizeBounds.size_le_self M
    dsimp [T]
    omega
  have hlevel : Nat.clog 2 K ≤ T := by
    have h := clog_two_le_successor K
    dsimp [T]
    omega
  have hpower : 2 ^ Nat.clog 2 K ≤ 2 * T := by
    have h := power_clog_le_double K
    dsimp [T]
    omega
  have hnodes : sortNodes (Nat.clog 2 K) ≤ 8 * T ^ 2 := by
    have h := sortNodes_clog_poly K
    have hKT : K + 1 ≤ T := by dsimp [T]; omega
    have hsq : (K + 1) ^ 2 ≤ T ^ 2 :=
      Nat.pow_le_pow_left hKT 2
    nlinarith
  have hlinear : 44 * 2 ^ Nat.clog 2 K + 132 ≤ 220 * T := by
    omega
  have hproduct :
      (44 * 2 ^ Nat.clog 2 K + 132) *
          sortNodes (Nat.clog 2 K) ≤
        1760 * T ^ 3 := by
    have h := Nat.mul_le_mul hlinear hnodes
    nlinarith
  have hT2 : T ≤ T ^ 2 := by nlinarith
  have hT3 : T ^ 2 ≤ T ^ 3 := by
    have h := Nat.mul_le_mul_left (T ^ 2) hT
    simpa [pow_succ] using h
  dsimp [scalarSetupCost, scalarParameterPolynomial]
  change (26 + (12 * Nat.size M + 12 + 36)) +
      ((12 * Nat.clog 2 K + 25) +
        ((44 * 2 ^ Nat.clog 2 K + 132) *
          sortNodes (Nat.clog 2 K) + 4) + 2) + 106 ≤
      10000 * T ^ 3
  nlinarith

/-- This is a polynomial expression in the Boolean word length: the
copy count is `3 L³` when both unary dimensions are bounded by `L`. -/
def scalarInputPolynomial (L : ℕ) : ℕ :=
  10000 * (paperCopyCount L L + L + 2) ^ 3

theorem scalarSetupCost_le_inputPolynomial
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) :
    scalarSetupCost N M ≤
      scalarInputPolynomial (strongSpernerCircuitBits C).length := by
  let L := (strongSpernerCircuitBits C).length
  have hd := dimensions_le_word_length C
  have hN : N ≤ L := by omega
  have hM : M ≤ L := by omega
  have hK : paperCopyCount N M ≤ paperCopyCount L L := by
    unfold paperCopyCount
    gcongr
  have hsum : paperCopyCount N M + M + 2 ≤
      paperCopyCount L L + L + 2 := by omega
  have hpow := Nat.pow_le_pow_left hsum 3
  exact (scalarSetupCost_le_parameterPolynomial N M).trans
    (by simpa [scalarParameterPolynomial, scalarInputPolynomial, L]
      using Nat.mul_le_mul_left 10000 hpow)

end StrongSpernerPhysicalScalarPolynomial
end FairDivision.FE.Hardness
