import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTFinEquiv
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTDetected

/-!
# One fixed-shape Lax program for the detected FE tight-row mask

The program uses the explicit manuscript row and coordinate order. Its
dimensions depend only on `n,m`. The rational Boolean mask changes
matrix entries, not row or column indices. At the selected optimizer the
program is feasible, and every feasible output decodes to an exact FE
KKT certificate.

This file is
-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476.LinearProgram

/-- The literal detected-row mask in manuscript row order. -/
def spernerQPPaddedDetectedMask {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ : ℚ)
    (w : Fin n → ℚ) (x : SpernerRationalQPPoint n m)
    (D C : ℕ) : SpernerQPRow n m → Bool :=
  fun row => spernerQPDetectedTightMask v rho M₀ w x D C
    ((spernerQPRowFinEquiv n m) row)

/-- Fixed-size exact rational LP passed to the imported Lax solver. -/
def spernerQPPaddedKKTProgram {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (mask : SpernerQPRow n m → Bool) :
    Program ℚ (spernerQPPaddedKKTRowCount n m)
      (spernerQPPaddedKKTSplitCount n m) :=
  spernerQPPaddedKKTNonnegativeLP v rho M₀ lam w mask
    (spernerQPPaddedKKTRowFinEquiv n m)
    (spernerQPPaddedKKTSplitFinEquiv n m)

/-- Every feasible fixed-shape LP solution gives the literal exact
selected-price KKT certificate. -/
noncomputable def spernerQPPaddedKKTProgram_decode
    {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (mask : SpernerQPRow n m → Bool)
    (x : Fin (spernerQPPaddedKKTSplitCount n m) → ℚ)
    (hx : PrimalFeasible
      (spernerQPPaddedKKTProgram v rho M₀ lam w mask) x) :
    Σ y : SpernerRationalQPPoint n m,
      SpernerRationalQPKKT v rho M₀ lam w y :=
  spernerQPPaddedKKTNonnegativeLP_decode v rho M₀ lam w mask
    (spernerQPPaddedKKTRowFinEquiv n m)
    (spernerQPPaddedKKTSplitFinEquiv n m) x hx

/-- At a correctly detected tight-row mask, the fixed-shape LP has
an exact feasible point, obtained by padding a selected KKT witness. -/
theorem spernerQPPaddedKKTProgram_feasible_of_detected_tight
    {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (y x : SpernerRationalQPPoint n m)
    (cert : SpernerRationalQPKKT v rho M₀ lam w y)
    (D C : ℕ)
    (hdetected : spernerQPDetectedTightRows v rho M₀ w x D C =
      spernerQPTightRows v rho M₀ w y) :
    ∃ u : Fin (spernerQPPaddedKKTSplitCount n m) → ℚ,
      PrimalFeasible
        (spernerQPPaddedKKTProgram v rho M₀ lam w
          (spernerQPPaddedDetectedMask v rho M₀ w x D C)) u := by
  let mask := spernerQPPaddedDetectedMask v rho M₀ w x D C
  let padded : SpernerQPPaddedKKT v rho M₀ lam w y mask :=
    spernerQPPaddedKKT_of_detected_tight
      v rho M₀ lam w y x cert D C hdetected
  let u := LaxFiniteLP.toFin
    (spernerQPPaddedKKTSplitFinEquiv n m)
    (paddedKKTSplitPoint
      (spernerQPPaddedPoint y padded.multiplier))
  refine ⟨u, ?_⟩
  exact spernerQPPaddedKKTNonnegativeLP_encode
    v rho M₀ lam w y mask padded
    (spernerQPPaddedKKTRowFinEquiv n m)
    (spernerQPPaddedKKTSplitFinEquiv n m)

end FairDivision.FE
