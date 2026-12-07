import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTPrepareWords
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTLaxSolver
import ArithmeticPrograms.LinearProgramming.LaxExactLPFunctionComposition

/-!
# Uniform function-level exact LP call for an FE recovery query

The pure preprocessor is now a single total function on word lists. Once its
costed `RamPolytime` proof is supplied, the pinned RAM-to-TM and polynomial
composition theorems immediately certify the exact Lax call. For canonical
queries with a feasible detected-mask LP, the solver returns an optimal
certificate. Parsing selected FE coordinates still needs the retained query
dimensions and a costed parser.


-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax218471.PolynomialTime
open Lax759944.BinaryWordEncoding
open Lax109476.RationalEncoding
open Lax109476.LinearProgram
open Lax109476.RationalCertificates

noncomputable def spernerQPPaddedKKTRecoverWords : List ℕ → List ℕ :=
  Lax109476Proofs.RamUniformSolver.solve ∘
    spernerQPPaddedKKTPrepareWords

theorem spernerQPPaddedKKTRecoverWords_polytime_of_prepare
    (hprepare : Lax759944.RamPolytime.RamPolytime
      spernerQPPaddedKKTPrepareWords) :
    Polytime encode encode spernerQPPaddedKKTRecoverWords := by
  have hpre : Polytime encode encode
      spernerQPPaddedKKTPrepareWords :=
    Lax759944Proofs.ForwardRamToTM.ramPolytime_to_turingPolytime
      hprepare
  have hsolver : Polytime encode encode
      Lax109476Proofs.RamUniformSolver.solve :=
    Lax759944Proofs.ForwardRamToTM.ramPolytime_to_turingPolytime
      Lax109476Proofs.RamUniformSolver.polynomial_time
  exact Lax218471Proofs.Combinators.comp hpre hsolver

theorem spernerQPPaddedKKTRecoverWords_optimal
    (q : SpernerQPPaddedKKTQuery)
    (hfeasible : ∃ z : Fin
      (spernerQPPaddedKKTSplitCount q.n q.m) → ℚ,
      PrimalFeasible
        (spernerQPPaddedKKTProgram
          q.v q.rho q.M₀ q.lam q.w
          (spernerQPPaddedDetectedMask
            q.v q.rho q.M₀ q.w q.x q.D q.C)) z) :
    ∃ z : Fin (spernerQPPaddedKKTSplitCount q.n q.m) → ℚ,
      ∃ dual : Fin (spernerQPPaddedKKTRowCount q.n q.m) → ℚ,
      spernerQPPaddedKKTRecoverWords q.encode =
        encodeCertificate (.optimal z dual) ∧
      IsValidCertificate
        (spernerQPPaddedKKTProgram
          q.v q.rho q.M₀ q.lam q.w
          (spernerQPPaddedDetectedMask
            q.v q.rho q.M₀ q.w q.x q.D q.C))
        (.optimal z dual) := by
  obtain ⟨z, dual, hwords, hvalid, _⟩ :=
    spernerQPPaddedKKTLaxSolver_exact_of_feasible
      q.v q.rho q.M₀ q.lam q.w
      (spernerQPPaddedDetectedMask
        q.v q.rho q.M₀ q.w q.x q.D q.C) hfeasible
  refine ⟨z, dual, ?_, hvalid⟩
  simpa [spernerQPPaddedKKTRecoverWords,
    spernerQPPaddedKKTPrepareWords_encode,
    SpernerQPPaddedKKTQuery.programWords] using hwords

end FairDivision.FE
