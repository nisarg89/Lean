import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerRecordedSlotCommonLabel
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalTableInputBits
import ArithmeticPrograms.Rational.SparseRationalArithmeticCost

/-!
# Query-independent input-denominator budget for FE closed label regions

The FE cell freezes the QP active rows, recorded price signs, signed slots,
and positive-part branches. None of those choices changes the rational
instance parameters. This module records one deliberately coarse denominator
budget built solely from the valuation table and six rational parameters.
Its binary length is linear in the encoded input arithmetic length.

This does not yet prove that the budget clears every affine coefficient:
that requires the exact rational-residual scaling identity and the explicit
coefficient extraction from `SpernerRecordedSlotQueryRows` and the branch
forms. In particular, no query coordinate or continuous witness appears in
this budget. The denominator-height theorems in this module have been checked by Lean.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Sum of canonical numerator and denominator lengths for the six fixed
rational parameters in the manuscript's FE label construction. -/
def spernerRecordedQueryParameterBits
    (rho eps lam M₀ gamma delta : ℚ) : ℕ :=
  sparseRatBits rho + sparseRatBits eps + sparseRatBits lam +
    sparseRatBits M₀ + sparseRatBits gamma + sparseRatBits delta

/-- A query-independent common-denominator budget. The table factor is
Mathlib's common valuation denominator; each scalar factor is positive. -/
def spernerRecordedQueryInputDen {n m : ℕ}
    (v : Fin n → Fin m → ℚ)
    (rho eps lam M₀ gamma delta : ℚ) : ℕ :=
  rationalTableDen v * rho.den * eps.den * lam.den *
    M₀.den * gamma.den * delta.den

/-- The budget is positive even for an empty valuation table. -/
theorem spernerRecordedQueryInputDen_pos {n m : ℕ}
    (v : Fin n → Fin m → ℚ)
    (rho eps lam M₀ gamma delta : ℚ) :
    0 < spernerRecordedQueryInputDen v rho eps lam M₀ gamma delta := by
  unfold spernerRecordedQueryInputDen
  exact Nat.mul_pos
    (Nat.mul_pos
      (Nat.mul_pos
        (Nat.mul_pos
          (Nat.mul_pos
            (Nat.mul_pos (rationalTableDen_pos v) rho.den_pos)
              eps.den_pos)
            lam.den_pos)
          M₀.den_pos)
        gamma.den_pos)
      delta.den_pos

/-- The fixed denominator budget has polynomial binary length in the
valuation table and scalar parameter input lengths. It is independent of
all cell vertices, active sets, sign choices, slots, and KKT/LP witnesses. -/
theorem natSize_spernerRecordedQueryInputDen_le {n m : ℕ}
    (v : Fin n → Fin m → ℚ)
    (rho eps lam M₀ gamma delta : ℚ) :
    Nat.size (spernerRecordedQueryInputDen v rho eps lam M₀ gamma delta) ≤
      1 + rationalTableInputBits v +
        spernerRecordedQueryParameterBits rho eps lam M₀ gamma delta := by
  let D := rationalTableDen v
  have h₁ := natSize_mul_le D rho.den
  have h₂ := natSize_mul_le (D * rho.den) eps.den
  have h₃ := natSize_mul_le (D * rho.den * eps.den) lam.den
  have h₄ := natSize_mul_le (D * rho.den * eps.den * lam.den) M₀.den
  have h₅ := natSize_mul_le
    (D * rho.den * eps.den * lam.den * M₀.den) gamma.den
  have h₆ := natSize_mul_le
    (D * rho.den * eps.den * lam.den * M₀.den * gamma.den)
    delta.den
  have hD := natSize_rationalTableDen_le_inputBits v
  unfold spernerRecordedQueryInputDen spernerRecordedQueryParameterBits
    sparseRatBits at *
  dsimp only [D] at *
  omega

/-- Squaring the same budget still has polynomial binary length. A later
coefficient-clearing theorem may use this harmless extra factor. -/
theorem natSize_spernerRecordedQueryInputDen_sq_le {n m : ℕ}
    (v : Fin n → Fin m → ℚ)
    (rho eps lam M₀ gamma delta : ℚ) :
    Nat.size ((spernerRecordedQueryInputDen v
      rho eps lam M₀ gamma delta) ^ 2) ≤
      1 + 2 * (1 + rationalTableInputBits v +
        spernerRecordedQueryParameterBits rho eps lam M₀ gamma delta) := by
  have hpow := natSize_pow_le
    (spernerRecordedQueryInputDen v rho eps lam M₀ gamma delta) 2
  have hden := natSize_spernerRecordedQueryInputDen_le
    v rho eps lam M₀ gamma delta
  omega

end FairDivision.FE
