import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTProgram

/-!
# Feasible fixed-size KKT LP from an approximate FE QP point

The quantitative rational slack-gap classifier identifies the selected
optimizer's tight rows. The resulting Boolean mask makes the fixed-size
exact KKT LP feasible. The LP solver may then recover exact selected
potential and price coordinates.

This file is
-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476.LinearProgram

theorem spernerQPPaddedKKTProgram_feasible_of_objective_gap
    {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (y x : SpernerRationalQPPoint n m)
    (cert : SpernerRationalQPKKT v rho M₀ lam w y)
    (hM₀ : 0 ≤ M₀) (hlam : 0 < lam)
    (D C : ℕ) (hD : 1 ≤ D) (hC : 1 ≤ C)
    (hcoord : ∀ col : SpernerQPVar n m,
      (spernerQPVarValue y col).den ≤ D)
    (hrhs : ∀ row : SpernerQPRow n m,
      ((spernerQPRhs v rho M₀ row).eval w).den ≤ C)
    (η : ℚ) (hη : 0 < η)
    (hresolution : 4 * η <
      (1 : ℚ) / ((D ^ 2 * C : ℕ) : ℚ) ^ 2)
    (hx : SpernerRationalQPFeasible v
      (spernerRationalWeight n rho w) M₀ x)
    (hsmall : spernerRationalQPObjective lam x -
      spernerRationalQPObjective lam y < lam * η ^ 2) :
    ∃ u : Fin (spernerQPPaddedKKTSplitCount n m) → ℚ,
      PrimalFeasible
        (spernerQPPaddedKKTProgram v rho M₀ lam w
          (spernerQPPaddedDetectedMask v rho M₀ w x D C)) u := by
  have hdetected := spernerQPDetectedTightRows_eq_of_objective_gap
    v rho M₀ lam w y x cert hM₀ hlam D C hD hC
    hcoord hrhs η hη hresolution hx hsmall
  exact spernerQPPaddedKKTProgram_feasible_of_detected_tight
    v rho M₀ lam w y x cert D C hdetected

end FairDivision.FE
