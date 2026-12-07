import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTQueryHeight
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTPrepareWords
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTLPInputBits
import Lax109476Proofs.RamResourcePolynomial
import Mathlib.Tactic

/-!
# Binary size of the FE padded KKT program from its canonical query

The fixed-size exact LP has a polynomial binary size measured in the
actual FE query tape, uniformly over the detected mask. This makes the
published LP solver's output-size polynomial usable at the FE call site.


-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax759944.BinaryWordEncoding
open Lax109476.RationalEncoding
open Lax109476Proofs.RamResourcePolynomial
open Polynomial

def spernerQPPaddedKKTQueryLPBitCap (L : ℕ) : ℕ :=
  let R := spernerQPPaddedKKTRowCount L L
  let S := spernerQPPaddedKKTSplitCount L L
  R + S + 2 + (R * S + R + S) * (24 + 12 * L)

theorem SpernerQPPaddedKKTQuery.programWords_bitSize_le
    (q : SpernerQPPaddedKKTQuery) (L : ℕ)
    (hL : bitSize q.encode ≤ L) :
    bitSize q.programWords ≤ spernerQPPaddedKKTQueryLPBitCap L := by
  obtain ⟨hv, hrho, hM₀, hlam, hw, _, _, _⟩ :=
    q.height_of_bitSize L hL
  obtain ⟨hnInput, hmInput⟩ := q.dimensions_le_bitSize
  have hn : q.n ≤ L := hnInput.trans hL
  have hm : q.m ≤ L := hmInput.trans hL
  have hpow : L < 2 ^ L := Nat.lt_two_pow_self
  have hnH : q.n ≤ 2 ^ L := hn.trans hpow.le
  have hmH : q.m ≤ 2 ^ L := hm.trans hpow.le
  have hprogram := spernerQPPaddedKKTProgram_bitSize_le_polynomial
    q.v q.rho q.M₀ q.lam q.w
    (spernerQPPaddedDetectedMask
      q.v q.rho q.M₀ q.w q.x q.D q.C)
    (2 ^ L) (by omega) hnH hmH hv hrho hM₀ hlam hw
  let R₁ := spernerQPPaddedKKTRowCount q.n q.m
  let S₁ := spernerQPPaddedKKTSplitCount q.n q.m
  let R₂ := spernerQPPaddedKKTRowCount L L
  let S₂ := spernerQPPaddedKKTSplitCount L L
  have hnm := Nat.mul_le_mul hn hm
  have hR : R₁ ≤ R₂ := by
    dsimp [R₁, R₂, spernerQPPaddedKKTRowCount,
      spernerQPRowCount]
    nlinarith
  have hS : S₁ ≤ S₂ := by
    dsimp [S₁, S₂, spernerQPPaddedKKTSplitCount,
      spernerQPRowCount]
    nlinarith
  have hN : R₁ * S₁ + R₁ + S₁ ≤ R₂ * S₂ + R₂ + S₂ :=
    Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul hR hS) hR) hS
  have hproduct := Nat.mul_le_mul_right
    (12 + 12 * Nat.size (2 ^ L)) hN
  calc
    bitSize q.programWords = bitSize
        (encodeProgram (spernerQPPaddedKKTProgram
          q.v q.rho q.M₀ q.lam q.w
          (spernerQPPaddedDetectedMask
            q.v q.rho q.M₀ q.w q.x q.D q.C))) := rfl
    _ ≤ spernerQPPaddedKKTLPInputBitCap q.n q.m (2 ^ L) := hprogram
    _ ≤ spernerQPPaddedKKTLPInputBitCap L L (2 ^ L) := by
      change R₁ + S₁ + 2 + (R₁ * S₁ + R₁ + S₁) *
        (12 + 12 * Nat.size (2 ^ L)) ≤
          R₂ + S₂ + 2 + (R₂ * S₂ + R₂ + S₂) *
            (12 + 12 * Nat.size (2 ^ L))
      exact Nat.add_le_add
        (Nat.add_le_add_right (Nat.add_le_add hR hS) 2) hproduct
    _ = spernerQPPaddedKKTQueryLPBitCap L := by
      dsimp only [spernerQPPaddedKKTLPInputBitCap,
        spernerQPPaddedKKTQueryLPBitCap]
      rw [Nat.size_pow]
      ring

/-- An explicit polynomial whose evaluation is the input-size cap. -/
noncomputable def spernerQPPaddedKKTQueryLPBitPolynomial : Polynomial ℕ :=
  let R := C 4 * X ^ 2 + C 34 * X
  let S := C 2 * X ^ 2 + C 20 * X
  R + S + C 2 + (R * S + R + S) * (C 24 + C 12 * X)

theorem spernerQPPaddedKKTQueryLPBitCap_polynomial :
    HasPolynomial spernerQPPaddedKKTQueryLPBitCap := by
  unfold HasPolynomial
  refine ⟨spernerQPPaddedKKTQueryLPBitPolynomial, ?_⟩
  intro L
  simp only [spernerQPPaddedKKTQueryLPBitPolynomial,
    spernerQPPaddedKKTQueryLPBitCap,
    spernerQPPaddedKKTRowCount,
    spernerQPPaddedKKTSplitCount, spernerQPRowCount,
    eval_add, eval_mul, eval_pow, eval_C, eval_X]
  ring

end FairDivision.FE
