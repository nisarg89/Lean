import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTLaxSolver
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTOutputCoordinates
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerRationalQPKKTRealSelected

/-!
# Selected FE potential and price coordinates from the padded LP

The actual fixed-size LP solver may return any feasible KKT witness.
Strict convexity of the original selected-price QP identifies its
potential and price coordinates with the selected real optimizer.

This file is
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization
open Lax109476.LinearProgram
open Lax109476.RationalCertificates
open Lax109476.RationalEncoding

theorem spernerQPPaddedKKTLaxSolver_selected_of_feasible {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (mask : SpernerQPRow n m → Bool)
    (hfeasible : ∃ z : Fin (spernerQPPaddedKKTSplitCount n m) → ℚ,
      PrimalFeasible
        (spernerQPPaddedKKTProgram v rho M₀ lam w mask) z)
    (hM₀ : 0 ≤ M₀) (hlam : 0 < lam)
    (selected : DualPoint n m)
    (hselected : selected ∈ dualFeasibleBox
      (fun i g => (v i g : ℝ))
      (fun i => (spernerRationalWeight n rho w i : ℝ)) (M₀ : ℝ))
    (hselectedOptimal : ∀ z ∈ dualFeasibleBox
      (fun i g => (v i g : ℝ))
      (fun i => (spernerRationalWeight n rho w i : ℝ)) (M₀ : ℝ),
      regularizedDualObjective (lam : ℝ) selected ≤
        regularizedDualObjective (lam : ℝ) z) :
    let P := spernerQPPaddedKKTProgram v rho M₀ lam w mask
    ∃ z : Fin (spernerQPPaddedKKTSplitCount n m) → ℚ,
      ∃ dual : Fin (spernerQPPaddedKKTRowCount n m) → ℚ,
      Lax109476Proofs.RamUniformSolver.solve (encodeProgram P) =
        encodeCertificate (.optimal z dual) ∧
      IsValidCertificate P (.optimal z dual) ∧
      ∃ recovered : SpernerRationalQPPoint n m,
        ∃ cert : SpernerRationalQPKKT v rho M₀ lam w recovered,
          ((fun i => (recovered.xi i : ℝ)),
            fun g => (recovered.price g : ℝ)) = selected ∧
          (∀ col : SpernerQPVar n m,
            spernerQPVarValue recovered col =
              z ((spernerQPPaddedKKTSplitFinEquiv n m)
                (.inl (.inl col))) -
              z ((spernerQPPaddedKKTSplitFinEquiv n m)
                (.inr (.inl col)))) := by
  obtain ⟨z, dual, hwords, hvalid, _⟩ :=
    spernerQPPaddedKKTLaxSolver_exact_of_feasible
      v rho M₀ lam w mask hfeasible
  let decoded := spernerQPPaddedKKTProgram_decode
    v rho M₀ lam w mask z hvalid.1
  have heq := SpernerRationalQPKKT.eq_selected_real
    v rho M₀ lam w decoded.1 hM₀ hlam decoded.2
    selected hselected hselectedOptimal
  refine ⟨z, dual, hwords, hvalid, decoded.1, decoded.2,
    heq, ?_⟩
  intro col
  exact spernerQPPaddedKKTProgram_decode_varValue
    v rho M₀ lam w mask z hvalid.1 col

end FairDivision.FE
