import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTGapProgram
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTLaxSelectedOutput

/-!
# Exact selected FE output after quantitative active-row detection

An exactly feasible approximate rational QP point with a sufficiently
small objective gap determines the tight-row mask. The fixed-size LP on
that mask has a feasible point, so the actual imported solver returns an
exact rational KKT point. Its potential and price coordinates coincide
with the selected real optimizer, with explicit reply-vector locations.

This file is
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization
open Lax109476.LinearProgram
open Lax109476.RationalCertificates
open Lax109476.RationalEncoding

theorem spernerQPPaddedKKTLaxSolver_selected_of_objective_gap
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
      spernerRationalQPObjective lam y < lam * η ^ 2)
    (selected : DualPoint n m)
    (hselected : selected ∈ dualFeasibleBox
      (fun i g => (v i g : ℝ))
      (fun i => (spernerRationalWeight n rho w i : ℝ)) (M₀ : ℝ))
    (hselectedOptimal : ∀ z ∈ dualFeasibleBox
      (fun i g => (v i g : ℝ))
      (fun i => (spernerRationalWeight n rho w i : ℝ)) (M₀ : ℝ),
      regularizedDualObjective (lam : ℝ) selected ≤
        regularizedDualObjective (lam : ℝ) z) :
    let mask := spernerQPPaddedDetectedMask v rho M₀ w x D C
    let P := spernerQPPaddedKKTProgram v rho M₀ lam w mask
    ∃ z : Fin (spernerQPPaddedKKTSplitCount n m) → ℚ,
      ∃ dual : Fin (spernerQPPaddedKKTRowCount n m) → ℚ,
      Lax109476Proofs.RamUniformSolver.solve (encodeProgram P) =
        encodeCertificate (.optimal z dual) ∧
      IsValidCertificate P (.optimal z dual) ∧
      ∃ recovered : SpernerRationalQPPoint n m,
        ∃ recoveredCert : SpernerRationalQPKKT
          v rho M₀ lam w recovered,
          ((fun i => (recovered.xi i : ℝ)),
            fun g => (recovered.price g : ℝ)) = selected ∧
          (∀ col : SpernerQPVar n m,
            spernerQPVarValue recovered col =
              z ((spernerQPPaddedKKTSplitFinEquiv n m)
                (.inl (.inl col))) -
              z ((spernerQPPaddedKKTSplitFinEquiv n m)
                (.inr (.inl col)))) := by
  have hfeasible := spernerQPPaddedKKTProgram_feasible_of_objective_gap
    v rho M₀ lam w y x cert hM₀ hlam D C hD hC
    hcoord hrhs η hη hresolution hx hsmall
  exact spernerQPPaddedKKTLaxSolver_selected_of_feasible
    v rho M₀ lam w
    (spernerQPPaddedDetectedMask v rho M₀ w x D C)
    hfeasible hM₀ hlam selected hselected hselectedOptimal

end FairDivision.FE
