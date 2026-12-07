import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPSelectedCoordinateGap
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Dual.SpernerQPActiveSlackClassification

/-!
# The selected FE QP active set from an exact objective-gap bound

This module composes a concrete KKT witness, strong convexity in `xi,p`,
canonicalization of the auxiliary positive part, and the rational slack gap.
The resulting test uses only exact rational comparisons at a feasible
approximation. A polynomial-time algorithm producing that approximation and
input-derived choices of `D,C,eta` are separate.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A close enough feasible QP point identifies every exactly tight row of
the selected-price KKT solution by a fixed rational slack threshold. -/
theorem SpernerRationalQPKKT.active_from_objective_gap {n m : ℕ}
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
      (1 : ℚ) / ((D ^ 2 * C : ℕ) : ℚ)^2)
    (hx : SpernerRationalQPFeasible v
      (spernerRationalWeight n rho w) M₀ x)
    (hsmall : spernerRationalQPObjective lam x -
      spernerRationalQPObjective lam y < lam * η^2) :
    SpernerRationalQPFeasible v
      (spernerRationalWeight n rho w) M₀
      (spernerQPPositivePart x) ∧
    ∀ row : SpernerQPRow n m,
      (spernerQPRowValue row y =
        (spernerQPRhs v rho M₀ row).eval w) ↔
      (spernerQPRowValue row (spernerQPPositivePart x) -
        (spernerQPRhs v rho M₀ row).eval w ≤
        ((1 : ℚ) / ((D ^ 2 * C : ℕ) : ℚ)^2) / 2) := by
  have hy : IsSpernerRationalQPOptimum v
      (spernerRationalWeight n rho w) M₀ lam y :=
    cert.optimal_rational v rho M₀ lam w y hlam.le
  obtain ⟨hxi, hprice⟩ :=
    cert.xi_price_close v rho M₀ lam w y x hlam η hη hx hsmall
  exact spernerQPActive_iff_canonicalApprox_slack_le
    v rho M₀ lam w y x D C η hM₀ hD hC hη.le
    hresolution hy hx hcoord hrhs
    (fun i => (hxi i).le) (fun g => (hprice g).le)

end FairDivision.FE
