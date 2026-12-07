import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLPSolver
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedSupportCorrectionLPSolver
import Lax109476Proofs.RamUniformSolver
import Mathlib.Tactic

/-!
# A successful actual recovery answer supplies LP feasibility

The exact solver validates its own actual certificate. Either successful
primal-bearing constructor therefore supplies a rational feasible point;
the infeasibility constructor is incompatible with an answer returned
by either recovery decoder. This is an adapter to the imported solver's
correctness theorem, not an additional feasibility assumption.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RecoveryFeasibleOfAnswer

open Lax109476.LinearProgram Lax109476.RationalCertificates
open Lax109476.RationalEncoding
open FairDivision.Optimization

/-- The first recovery decoder can return a matrix only from a feasible
primal in the actual certificate. -/
theorem column {n : ℕ} (allowed : Fin n → Fin n → Bool)
    (Y : Fin n → Fin n → ℚ) (q : Fin n → ℚ) (M : ℚ)
    (F : Fin n → Fin n → ℚ)
    (h : SourceColumnLP.solveColumn? allowed Y q M = some F) :
    ∃ z, PrimalFeasible (SourceColumnLP.program allowed Y q M) z := by
  obtain ⟨certificate, hWords, hValid⟩ := Lax109476Proofs.RamUniformSolver.correct
    (Fintype.card (SourceColumnLP.Constraint n)) (Fintype.card (SourceColumnLP.Variable n))
    (SourceColumnLP.program allowed Y q M)
  cases certificate with
  | optimal z dual => exact ⟨z, hValid.1⟩
  | unbounded z direction => exact ⟨z, hValid.1⟩
  | infeasible dual =>
      simp [SourceColumnLP.solveColumn?, hWords, LaxCertificateDecoder.readCertificate_encode] at h

/-- The same argument applies to the actual correction decoder. -/
theorem correction {n : ℕ} (allowed : Fin n → Fin n → Bool)
    (Y : Fin n → Fin n → ℚ) (budget : ℚ) (Z : Fin n → Fin n → ℚ)
    (h : SupportCorrectionLP.solveCorrection? allowed Y budget = some Z) :
    ∃ z, PrimalFeasible (SupportCorrectionLP.program allowed Y budget) z := by
  obtain ⟨certificate, hWords, hValid⟩ := Lax109476Proofs.RamUniformSolver.correct
    (Fintype.card (SupportCorrectionLP.Constraint n)) (Fintype.card (SupportCorrectionLP.Variable n))
    (SupportCorrectionLP.program allowed Y budget)
  cases certificate with
  | optimal z dual => exact ⟨z, hValid.1⟩
  | unbounded z direction => exact ⟨z, hValid.1⟩
  | infeasible dual =>
      simp [SupportCorrectionLP.solveCorrection?, hWords, LaxCertificateDecoder.readCertificate_encode] at h

end RecoveryFeasibleOfAnswer
end FairDivision.FE.Hardness
