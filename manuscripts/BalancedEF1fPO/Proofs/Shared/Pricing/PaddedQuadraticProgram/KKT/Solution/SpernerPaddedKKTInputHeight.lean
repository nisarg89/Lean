import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTProgram
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPKKTConcreteQueryHeight
import Lax109476Proofs.RecoveryArithmeticBounds

/-!
# Uniform rational height for the fixed-size padded KKT LP

Masking selects a coefficient or zero; it never performs rational
arithmetic. The same `4H^6` component envelope used by the compact
active-set LP therefore bounds every fixed-size Lax datum. A generic
Lax serialization theorem then bounds the exact encoded input length.

This file is
-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476.LinearProgram
open Lax109476.RationalEncoding
open Lax759944.BinaryWordEncoding
open Lax109476Proofs.RationalArithmeticBounds

theorem paddedKKTMatrix_height
    {V R : Type*} [DecidableEq V] [DecidableEq R]
    (Q : V → ℚ) (A : R → V → ℚ) (mask : R → Bool)
    (B : ℕ) (hB : 1 ≤ B)
    (hQ : ∀ j, Height (Q j) B)
    (hA : ∀ r j, Height (A r j) B)
    (row : PaddedKKTRow V R) (col : PaddedKKTColumn V R) :
    Height (paddedKKTMatrix Q A mask row col) B := by
  have hzero : Height (0 : ℚ) B := height_mono 0 height_zero hB
  have hone : Height (1 : ℚ) B := height_nat 1 B hB hB
  have hmone : Height (-1 : ℚ) B := height_neg 1 B hone
  cases row with
  | primal r =>
      cases col with
      | inl j => simpa [paddedKKTMatrix] using hA r j
      | inr s => simpa [paddedKKTMatrix] using hzero
  | multiplier r =>
      cases col with
      | inl j => simpa [paddedKKTMatrix] using hzero
      | inr s =>
          by_cases hrs : r = s
          · simpa [paddedKKTMatrix, hrs] using hone
          · simpa [paddedKKTMatrix, hrs] using hzero
  | stationarityLower j =>
      cases col with
      | inl k =>
          by_cases hjk : j = k
          · simpa [paddedKKTMatrix, hjk] using height_neg (Q j) B (hQ j)
          · simpa [paddedKKTMatrix, hjk] using hzero
      | inr r => simpa [paddedKKTMatrix] using hA r j
  | stationarityUpper j =>
      cases col with
      | inl k =>
          by_cases hjk : j = k
          · simpa [paddedKKTMatrix, hjk] using hQ j
          · simpa [paddedKKTMatrix, hjk] using hzero
      | inr r =>
          simpa [paddedKKTMatrix] using height_neg (A r j) B (hA r j)
  | tightUpper r =>
      cases col with
      | inl j =>
          cases hm : mask r with
          | true =>
              simpa [paddedKKTMatrix, hm] using
                height_neg (A r j) B (hA r j)
          | false => simpa [paddedKKTMatrix, hm] using hzero
      | inr s => simpa [paddedKKTMatrix] using hzero
  | inactiveZero r =>
      cases col with
      | inl j => simpa [paddedKKTMatrix] using hzero
      | inr s =>
          cases hm : mask r with
          | true => simpa [paddedKKTMatrix, hm] using hzero
          | false =>
              by_cases hrs : r = s
              · subst s
                simpa [paddedKKTMatrix, hm] using hmone
              · simpa [paddedKKTMatrix, hm, hrs] using hzero

theorem paddedKKTRhs_height
    {V R : Type*} (c : V → ℚ) (b : R → ℚ)
    (mask : R → Bool) (B : ℕ) (hB : 1 ≤ B)
    (hc : ∀ j, Height (c j) B)
    (hb : ∀ r, Height (b r) B)
    (row : PaddedKKTRow V R) :
    Height (paddedKKTRhs c b mask row) B := by
  have hzero : Height (0 : ℚ) B := height_mono 0 height_zero hB
  cases row with
  | primal r => simpa [paddedKKTRhs] using hb r
  | multiplier r => simpa [paddedKKTRhs] using hzero
  | stationarityLower j => simpa [paddedKKTRhs] using hc j
  | stationarityUpper j =>
      simpa [paddedKKTRhs] using height_neg (c j) B (hc j)
  | tightUpper r =>
      cases hm : mask r with
      | true =>
          simpa [paddedKKTRhs, hm] using height_neg (b r) B (hb r)
      | false => simpa [paddedKKTRhs, hm] using hzero
  | inactiveZero r => simpa [paddedKKTRhs] using hzero

theorem paddedKKTSplitMatrix_height
    {V R : Type*} [DecidableEq V] [DecidableEq R]
    (Q : V → ℚ) (A : R → V → ℚ) (mask : R → Bool)
    (B : ℕ) (hB : 1 ≤ B)
    (hQ : ∀ j, Height (Q j) B)
    (hA : ∀ r j, Height (A r j) B)
    (row : PaddedKKTRow V R)
    (col : PaddedKKTSplitColumn V R) :
    Height (paddedKKTSplitMatrix Q A mask row col) B := by
  cases col with
  | inl col =>
      simpa [paddedKKTSplitMatrix] using
        paddedKKTMatrix_height Q A mask B hB hQ hA row col
  | inr col =>
      simpa [paddedKKTSplitMatrix] using
        height_neg _ B
          (paddedKKTMatrix_height Q A mask B hB hQ hA row col)

/-- Every exact encoded datum of the fixed-size FE KKT LP fits the
same common input-height envelope. -/
theorem spernerQPPaddedKKTProgram_data_height {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (mask : SpernerQPRow n m → Bool)
    (H : ℕ) (hH : 1 ≤ H)
    (hn : n ≤ H) (hm : m ≤ H)
    (hv : ∀ i g, Height (v i g) H)
    (hrho : Height rho H) (hM₀ : Height M₀ H)
    (hlam : Height lam H) (hw : ∀ i, Height (w i) H) :
    let P := spernerQPPaddedKKTProgram v rho M₀ lam w mask
    let B := 4 * H ^ 6
    (∀ i j, Height (P.A i j) B) ∧
      (∀ i, Height (P.b i) B) ∧
      (∀ j, Height (P.c j) B) := by
  let B := 4 * H ^ 6
  have hB : 1 ≤ B := (spernerQPKKTConcreteHeight_base H hH).1
  obtain ⟨hQ, hA, hc, hb⟩ :=
    spernerQPConcrete_components_height
      v rho M₀ lam w H hn hm hv hrho hM₀ hlam hw
  have hzero : Height (0 : ℚ) B := height_mono 0 height_zero hB
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    change Height (-(paddedKKTSplitMatrix
      (spernerQPQuadratic lam) spernerQPRowCoefficient mask
      ((spernerQPPaddedKKTRowFinEquiv n m).symm i)
      ((spernerQPPaddedKKTSplitFinEquiv n m).symm j))) B
    exact height_neg _ B
      (paddedKKTSplitMatrix_height
        (spernerQPQuadratic lam) spernerQPRowCoefficient
        mask B hB hQ hA _ _)
  · intro i
    change Height (-(paddedKKTRhs spernerQPLinear
      (fun row => (spernerQPRhs v rho M₀ row).eval w)
      mask ((spernerQPPaddedKKTRowFinEquiv n m).symm i))) B
    exact height_neg _ B
      (paddedKKTRhs_height spernerQPLinear
        (fun row => (spernerQPRhs v rho M₀ row).eval w)
        mask B hB hc hb _)
  · intro j
    change Height (0 : ℚ) B
    exact hzero

/-- Exact rational serialization length of the fixed-size LP. -/
theorem spernerQPPaddedKKTProgram_bitSize_le {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (mask : SpernerQPRow n m → Bool)
    (H : ℕ) (hH : 1 ≤ H)
    (hn : n ≤ H) (hm : m ≤ H)
    (hv : ∀ i g, Height (v i g) H)
    (hrho : Height rho H) (hM₀ : Height M₀ H)
    (hlam : Height lam H) (hw : ∀ i, Height (w i) H) :
    bitSize (encodeProgram
      (spernerQPPaddedKKTProgram v rho M₀ lam w mask)) ≤
      let R := spernerQPPaddedKKTRowCount n m
      let S := spernerQPPaddedKKTSplitCount n m
      R + S + 2 + (R * S + R + S) *
        (4 + 2 * Nat.size (4 * H ^ 6)) := by
  obtain ⟨hA, hb, hc⟩ :=
    spernerQPPaddedKKTProgram_data_height
      v rho M₀ lam w mask H hH hn hm
      hv hrho hM₀ hlam hw
  exact Lax109476Proofs.RecoveryArithmeticBounds.program_height_size
    (spernerQPPaddedKKTProgram v rho M₀ lam w mask)
    (4 * H ^ 6) hA hb hc

end FairDivision.FE
