import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerPaddedKKTInputHeight
import Lax109476Proofs.RationalSizeBounds
import Mathlib.Tactic

/-!
# Polynomial encoded-input budget for the fixed-size FE KKT LP

Unlike the compact active-set LP, both array dimensions are literal
polynomials in `n,m`. The binary input cap is uniform over all Boolean
mask patterns and all rational queries of the given common height.

This file is
-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476.RationalEncoding
open Lax759944.BinaryWordEncoding
open Lax109476Proofs.RationalArithmeticBounds
open Lax109476Proofs.RationalSizeBounds

def spernerQPPaddedKKTLPInputBitCap (n m H : ℕ) : ℕ :=
  let R := spernerQPPaddedKKTRowCount n m
  let S := spernerQPPaddedKKTSplitCount n m
  R + S + 2 + (R * S + R + S) * (12 + 12 * H.size)

theorem spernerQPPaddedKKTProgram_bitSize_le_polynomial
    {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (mask : SpernerQPRow n m → Bool)
    (H : ℕ) (hH : 1 ≤ H)
    (hn : n ≤ H) (hm : m ≤ H)
    (hv : ∀ i g, Height (v i g) H)
    (hrho : Height rho H) (hM₀ : Height M₀ H)
    (hlam : Height lam H) (hw : ∀ i, Height (w i) H) :
    bitSize (encodeProgram
      (spernerQPPaddedKKTProgram v rho M₀ lam w mask)) ≤
      spernerQPPaddedKKTLPInputBitCap n m H := by
  let R := spernerQPPaddedKKTRowCount n m
  let S := spernerQPPaddedKKTSplitCount n m
  have hsource := spernerQPPaddedKKTProgram_bitSize_le
    v rho M₀ lam w mask H hH hn hm hv hrho hM₀ hlam hw
  have hBsize : Nat.size (4 * H ^ 6) ≤ 4 + 6 * H.size := by
    have hmul := size_mul_le 4 (H ^ 6)
    have hpow := size_pow_le H 6
    have hfour : Nat.size 4 = 3 := by decide
    omega
  have hcoefficient : 4 + 2 * Nat.size (4 * H ^ 6) ≤
      12 + 12 * H.size := by omega
  have hproduct := Nat.mul_le_mul_left
    (R * S + R + S) hcoefficient
  change bitSize (encodeProgram
      (spernerQPPaddedKKTProgram v rho M₀ lam w mask)) ≤
    R + S + 2 + (R * S + R + S) *
      (4 + 2 * Nat.size (4 * H ^ 6)) at hsource
  change bitSize (encodeProgram
      (spernerQPPaddedKKTProgram v rho M₀ lam w mask)) ≤
    R + S + 2 + (R * S + R + S) * (12 + 12 * H.size)
  exact hsource.trans (Nat.add_le_add_left hproduct (R + S + 2))

end FairDivision.FE
