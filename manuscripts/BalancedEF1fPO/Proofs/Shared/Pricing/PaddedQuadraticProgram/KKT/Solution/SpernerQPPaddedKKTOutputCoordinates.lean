import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTProgram

/-!
# Exact coordinate locations in the fixed-size KKT solver reply

The LP solver returns two nonnegative copies of every unrestricted KKT
coordinate. This theorem identifies the manuscript QP coordinates as the
difference of those copies at the explicit `Fin` indices. A costed output
copy can read those two cells per coordinate and use rational subtraction.

This file is
-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476.LinearProgram

theorem spernerQPPaddedKKTProgram_decode_varValue
    {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (mask : SpernerQPRow n m → Bool)
    (x : Fin (spernerQPPaddedKKTSplitCount n m) → ℚ)
    (hx : PrimalFeasible
      (spernerQPPaddedKKTProgram v rho M₀ lam w mask) x)
    (col : SpernerQPVar n m) :
    spernerQPVarValue
        (spernerQPPaddedKKTProgram_decode
          v rho M₀ lam w mask x hx).1 col =
      x ((spernerQPPaddedKKTSplitFinEquiv n m)
        (.inl (.inl col))) -
      x ((spernerQPPaddedKKTSplitFinEquiv n m)
        (.inr (.inl col))) := by
  cases col <;>
    rfl

end FairDivision.FE
