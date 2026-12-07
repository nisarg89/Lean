import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerPaddedKKTNonnegativeLP
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.Programs.SpernerQPPaddedWeakBridge

/-!
# Literal FE QP in the fixed-size masked rational LP

The actual FE quadratic, linear term, inequality coefficients, and
right-hand sides instantiate the generic masked weak system. Any feasible
Lax vector decodes into an exact manuscript KKT certificate. Conversely,
a padded certificate canonically yields a feasible Lax vector.

This file is
-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476.LinearProgram

/-- Fixed-size zero-objective rational LP for the FE selected-price QP. -/
def spernerQPPaddedKKTNonnegativeLP {n m r s : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (mask : SpernerQPRow n m → Bool)
    (rows : PaddedKKTRow (SpernerQPVar n m)
      (SpernerQPRow n m) ≃ Fin r)
    (vars : PaddedKKTSplitColumn (SpernerQPVar n m)
      (SpernerQPRow n m) ≃ Fin s) :
    Program ℚ r s :=
  paddedKKTNonnegativeLP rows vars
    (spernerQPQuadratic lam) spernerQPLinear
    spernerQPRowCoefficient
    (fun row => (spernerQPRhs v rho M₀ row).eval w) mask

/-- An arbitrary feasible rational LP vector decodes to a full-row
masked KKT certificate, with the FE matrix represented literally. -/
noncomputable def spernerQPPaddedKKTNonnegativeLP_decodePadded
    {n m r s : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (mask : SpernerQPRow n m → Bool)
    (rows : PaddedKKTRow (SpernerQPVar n m)
      (SpernerQPRow n m) ≃ Fin r)
    (vars : PaddedKKTSplitColumn (SpernerQPVar n m)
      (SpernerQPRow n m) ≃ Fin s)
    (x : Fin s → ℚ)
    (hx : PrimalFeasible
      (spernerQPPaddedKKTNonnegativeLP v rho M₀ lam w mask rows vars) x) :
    Σ y : SpernerRationalQPPoint n m,
      SpernerQPPaddedKKT v rho M₀ lam w y mask := by
  let z : PaddedKKTColumn (SpernerQPVar n m)
      (SpernerQPRow n m) → ℚ :=
    paddedKKTUnsplitPoint (LaxFiniteLP.fromFin vars x)
  have hweak : PaddedKKTWeakSystem
      (spernerQPQuadratic lam) spernerQPLinear
      spernerQPRowCoefficient
      (fun row => (spernerQPRhs v rho M₀ row).eval w)
      mask z :=
    paddedKKTNonnegativeLP_decode rows vars
      (spernerQPQuadratic lam) spernerQPLinear
      spernerQPRowCoefficient
      (fun row => (spernerQPRhs v rho M₀ row).eval w)
      mask x hx
  exact ⟨spernerQPPaddedWeakPoint z,
    spernerQPPaddedKKT_of_weak v rho M₀ lam w mask z hweak⟩

/-- The public decoder exposes the original exact active-set certificate.
Its active set is precisely the true Boolean mask entries. -/
noncomputable def spernerQPPaddedKKTNonnegativeLP_decode
    {n m r s : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (mask : SpernerQPRow n m → Bool)
    (rows : PaddedKKTRow (SpernerQPVar n m)
      (SpernerQPRow n m) ≃ Fin r)
    (vars : PaddedKKTSplitColumn (SpernerQPVar n m)
      (SpernerQPRow n m) ≃ Fin s)
    (x : Fin s → ℚ)
    (hx : PrimalFeasible
      (spernerQPPaddedKKTNonnegativeLP v rho M₀ lam w mask rows vars) x) :
    Σ y : SpernerRationalQPPoint n m,
      SpernerRationalQPKKT v rho M₀ lam w y := by
  let padded :=
    spernerQPPaddedKKTNonnegativeLP_decodePadded
      v rho M₀ lam w mask rows vars x hx
  exact ⟨padded.1, padded.2.toCertificate⟩

/-- Every padded FE KKT witness gives an exact feasible point of the
fixed-size LP by splitting each rational coordinate into two signs. -/
theorem spernerQPPaddedKKTNonnegativeLP_encode
    {n m r s : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (y : SpernerRationalQPPoint n m)
    (mask : SpernerQPRow n m → Bool)
    (padded : SpernerQPPaddedKKT v rho M₀ lam w y mask)
    (rows : PaddedKKTRow (SpernerQPVar n m)
      (SpernerQPRow n m) ≃ Fin r)
    (vars : PaddedKKTSplitColumn (SpernerQPVar n m)
      (SpernerQPRow n m) ≃ Fin s) :
    PrimalFeasible
      (spernerQPPaddedKKTNonnegativeLP v rho M₀ lam w mask rows vars)
      (LaxFiniteLP.toFin vars
        (paddedKKTSplitPoint
          (spernerQPPaddedPoint y padded.multiplier))) := by
  exact paddedKKTNonnegativeLP_encode rows vars
    (spernerQPQuadratic lam) spernerQPLinear
    spernerQPRowCoefficient
    (fun row => (spernerQPRhs v rho M₀ row).eval w)
    mask (spernerQPPaddedPoint y padded.multiplier)
    (spernerQPPaddedKKT_weak_of_cert
      v rho M₀ lam w y mask padded)

/-- A feasible fixed-size FE LP cannot be unbounded: its objective is
the constant zero. -/
theorem spernerQPPaddedKKTNonnegativeLP_primalValue_zero
    {n m r s : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (mask : SpernerQPRow n m → Bool)
    (rows : PaddedKKTRow (SpernerQPVar n m)
      (SpernerQPRow n m) ≃ Fin r)
    (vars : PaddedKKTSplitColumn (SpernerQPVar n m)
      (SpernerQPRow n m) ≃ Fin s)
    (x : Fin s → ℚ) :
    primalValue
      (spernerQPPaddedKKTNonnegativeLP v rho M₀ lam w mask rows vars)
      x = 0 :=
  paddedKKTNonnegativeLP_primalValue_zero rows vars
    (spernerQPQuadratic lam) spernerQPLinear
    spernerQPRowCoefficient
    (fun row => (spernerQPRhs v rho M₀ row).eval w)
    mask x

end FairDivision.FE
