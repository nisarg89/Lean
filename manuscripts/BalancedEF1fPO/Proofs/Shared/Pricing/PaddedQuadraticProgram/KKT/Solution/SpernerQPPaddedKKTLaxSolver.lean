import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTProgram
import ArithmeticPrograms.LinearProgramming.LaxZeroObjectiveFeasibleSolver
import ArithmeticPrograms.LinearProgramming.LaxCertificateDecoder

/-!
# Actual exact LP solver on the fixed-size FE KKT program

The selected KKT witness makes the fixed-shape masked program feasible.
The imported total solver then returns an optimal certificate, and its
exact rational primal vector decodes to the original FE KKT witness.
Certificate parsing is the shared Lax decoder.

This file is
-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476.LinearProgram
open Lax109476.RationalCertificates
open Lax109476.RationalEncoding
open FairDivision.Optimization.LaxCertificateDecoder

theorem spernerQPPaddedKKTLaxSolver_exact_of_feasible {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (mask : SpernerQPRow n m → Bool)
    (hfeasible : ∃ u : Fin (spernerQPPaddedKKTSplitCount n m) → ℚ,
      PrimalFeasible
        (spernerQPPaddedKKTProgram v rho M₀ lam w mask) u) :
    let P := spernerQPPaddedKKTProgram v rho M₀ lam w mask
    ∃ u : Fin (spernerQPPaddedKKTSplitCount n m) → ℚ,
      ∃ dual : Fin (spernerQPPaddedKKTRowCount n m) → ℚ,
      Lax109476Proofs.RamUniformSolver.solve (encodeProgram P) =
        encodeCertificate (.optimal u dual) ∧
      IsValidCertificate P (.optimal u dual) ∧
      Nonempty (Σ y : SpernerRationalQPPoint n m,
        SpernerRationalQPKKT v rho M₀ lam w y) := by
  let P := spernerQPPaddedKKTProgram v rho M₀ lam w mask
  have hcost : ∀ j, P.c j = 0 := by
    intro j
    simp [P, spernerQPPaddedKKTProgram,
      spernerQPPaddedKKTNonnegativeLP,
      paddedKKTNonnegativeLP, LaxFiniteLP.toLaxProgram]
  obtain ⟨u, dual, hwords, hvalid⟩ :=
    FairDivision.Optimization.solve_zero_objective_optimal_of_feasible
      P hcost hfeasible
  let decoded := spernerQPPaddedKKTProgram_decode
    v rho M₀ lam w mask u hvalid.1
  exact ⟨u, dual, hwords, hvalid, ⟨decoded⟩⟩

/-- The existing exact certificate parser reads the actual solver reply
as an optimal pair on each feasible fixed-shape FE KKT program. -/
theorem spernerQPPaddedKKTLaxSolver_parsed_optimal_of_feasible
    {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (mask : SpernerQPRow n m → Bool)
    (hfeasible : ∃ u : Fin (spernerQPPaddedKKTSplitCount n m) → ℚ,
      PrimalFeasible
        (spernerQPPaddedKKTProgram v rho M₀ lam w mask) u) :
    let P := spernerQPPaddedKKTProgram v rho M₀ lam w mask
    ∃ u : Fin (spernerQPPaddedKKTSplitCount n m) → ℚ,
      ∃ dual : Fin (spernerQPPaddedKKTRowCount n m) → ℚ,
      readCertificate
        (spernerQPPaddedKKTRowCount n m)
        (spernerQPPaddedKKTSplitCount n m)
        (Lax109476Proofs.RamUniformSolver.solve
          (encodeProgram P)) = some (.optimal u dual) ∧
      PrimalFeasible P u ∧
      Nonempty (Σ y : SpernerRationalQPPoint n m,
        SpernerRationalQPKKT v rho M₀ lam w y) := by
  let P := spernerQPPaddedKKTProgram v rho M₀ lam w mask
  obtain ⟨u, dual, hwords, hvalid, hdecoded⟩ :=
    spernerQPPaddedKKTLaxSolver_exact_of_feasible
      v rho M₀ lam w mask hfeasible
  refine ⟨u, dual, ?_, hvalid.1, hdecoded⟩
  rw [hwords]
  exact readCertificate_encode (.optimal u dual)

end FairDivision.FE
