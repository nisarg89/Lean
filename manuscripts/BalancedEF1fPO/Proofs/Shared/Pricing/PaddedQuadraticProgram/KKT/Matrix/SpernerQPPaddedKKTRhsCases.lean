import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTProgram
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerRationalQPMatrix

/-!
# Exact RHS cases for the fixed padded KKT LP

The costed datum selector has only six row-family RHS branches. This table
states their exact Lax upper-bound values before row numbers are decoded.
The multiplier and inactive-zero branches are constant zero; only the primal
and enabled tightness branches use a QP inequality right-hand side.


-/

set_option autoImplicit false

namespace FairDivision.FE

private def P {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (mask : SpernerQPRow n m → Bool) :=
  spernerQPPaddedKKTProgram v rho M₀ lam w mask

private def rowIndex (n m : ℕ) :=
  spernerQPPaddedKKTRowFinEquiv n m

theorem padded_rhs_primal {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (mask : SpernerQPRow n m → Bool)
    (r : SpernerQPRow n m) :
    (P v rho M₀ lam w mask).b ((rowIndex n m) (.primal r)) =
      -(spernerQPRhs v rho M₀ r).eval w := by
  simp [P, rowIndex, spernerQPPaddedKKTProgram,
    spernerQPPaddedKKTNonnegativeLP, paddedKKTNonnegativeLP,
    LaxFiniteLP.toLaxProgram, paddedKKTRhs]

theorem padded_rhs_multiplier {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (mask : SpernerQPRow n m → Bool)
    (r : SpernerQPRow n m) :
    (P v rho M₀ lam w mask).b ((rowIndex n m) (.multiplier r)) = 0 := by
  simp [P, rowIndex, spernerQPPaddedKKTProgram,
    spernerQPPaddedKKTNonnegativeLP, paddedKKTNonnegativeLP,
    LaxFiniteLP.toLaxProgram, paddedKKTRhs]

theorem padded_rhs_stationarityLower {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (mask : SpernerQPRow n m → Bool)
    (j : SpernerQPVar n m) :
    (P v rho M₀ lam w mask).b
      ((rowIndex n m) (.stationarityLower j)) =
      -spernerQPLinear j := by
  simp [P, rowIndex, spernerQPPaddedKKTProgram,
    spernerQPPaddedKKTNonnegativeLP, paddedKKTNonnegativeLP,
    LaxFiniteLP.toLaxProgram, paddedKKTRhs]

theorem padded_rhs_stationarityUpper {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (mask : SpernerQPRow n m → Bool)
    (j : SpernerQPVar n m) :
    (P v rho M₀ lam w mask).b
      ((rowIndex n m) (.stationarityUpper j)) =
      spernerQPLinear j := by
  simp [P, rowIndex, spernerQPPaddedKKTProgram,
    spernerQPPaddedKKTNonnegativeLP, paddedKKTNonnegativeLP,
    LaxFiniteLP.toLaxProgram, paddedKKTRhs]

theorem padded_rhs_tightUpper {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (mask : SpernerQPRow n m → Bool)
    (r : SpernerQPRow n m) :
    (P v rho M₀ lam w mask).b ((rowIndex n m) (.tightUpper r)) =
      if mask r then (spernerQPRhs v rho M₀ r).eval w else 0 := by
  cases hm : mask r <;>
    simp [P, rowIndex, spernerQPPaddedKKTProgram,
      spernerQPPaddedKKTNonnegativeLP, paddedKKTNonnegativeLP,
      LaxFiniteLP.toLaxProgram, paddedKKTRhs, hm]

theorem padded_rhs_inactiveZero {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (mask : SpernerQPRow n m → Bool)
    (r : SpernerQPRow n m) :
    (P v rho M₀ lam w mask).b ((rowIndex n m) (.inactiveZero r)) = 0 := by
  simp [P, rowIndex, spernerQPPaddedKKTProgram,
    spernerQPPaddedKKTNonnegativeLP, paddedKKTNonnegativeLP,
    LaxFiniteLP.toLaxProgram, paddedKKTRhs]

theorem padded_rhs_dual {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (mask : SpernerQPRow n m → Bool)
    (i : Fin n) (g : Fin m) :
    (P v rho M₀ lam w mask).b
      ((rowIndex n m) (.primal (.dual i g))) =
      -(spernerRationalWeight n rho w i * v i g) := by
  rw [padded_rhs_primal, spernerQPRhs_dual_eval]

end FairDivision.FE
