import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLPDomain
import Lax109476Proofs.Certificates
import ArithmeticPrograms.LinearProgramming.LaxCertificateDecoder
import Mathlib.Tactic

/-!
# Exact rational optimum and dual for the common-gain LP

The proved uniform Lax solver returns an optimal rational primal/dual
certificate because the copied-market common-gain LP has a feasible
point and a finite upper objective bound. The encoded certificate word
is retained for the later physical answer map.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalCommonLP

open Lax109476.LinearProgram Lax109476.RationalCertificates
open Lax109476.RationalEncoding
open FairDivision.Optimization.LaxCertificateDecoder

/-- The exact solver's common-gain reply is necessarily an optimal
rational certificate. -/
theorem solve_commonLP_optimal {A : ℕ}
    (hA : 0 < A)
    (w x : Fin A → Fin A → ℚ)
    (hw : ∀ i g,
      0 ≤ (w i g : ℝ) ∧ (w i g : ℝ) ≤ 1)
    (hx : IsMatchingFractional
      (fun i g => (x i g : ℝ))) :
    let P := program w x
    ∃ primal : Fin (Fintype.card (CommonLPVar A)) → ℚ,
      ∃ dual : Fin (Fintype.card (CommonLPRow A)) → ℚ,
        Lax109476Proofs.RamUniformSolver.solve
          (encodeProgram P) =
          encodeCertificate (.optimal primal dual) ∧
        IsValidCertificate P (.optimal primal dual) := by
  let P := program w x
  have hfeasible := program_real_feasible w x hx
  have hbounded := program_real_bounded hA w x hw hx
  obtain ⟨certificate, hwords, hvalid⟩ :=
    Lax109476Proofs.RamUniformSolver.correct
      (Fintype.card (CommonLPRow A))
      (Fintype.card (CommonLPVar A)) P
  cases certificate with
  | optimal primal dual =>
      exact ⟨primal, dual, hwords, hvalid⟩
  | infeasible dual =>
      have hcorrect :=
        Lax109476Proofs.Certificates.certificate_soundness
          (Fintype.card (CommonLPRow A))
          (Fintype.card (CommonLPVar A)) P
          (.infeasible dual) hvalid
      exact False.elim (hcorrect hfeasible)
  | unbounded primal direction =>
      have hcorrect :=
        Lax109476Proofs.Certificates.certificate_soundness
          (Fintype.card (CommonLPRow A))
          (Fintype.card (CommonLPVar A)) P
          (.unbounded primal direction) hvalid
      exact False.elim (hcorrect.2 hbounded)

/-- The parsed actual solver word exposes the same rational optimum. -/
theorem read_commonLP_optimal {A : ℕ}
    (hA : 0 < A)
    (w x : Fin A → Fin A → ℚ)
    (hw : ∀ i g,
      0 ≤ (w i g : ℝ) ∧ (w i g : ℝ) ≤ 1)
    (hx : IsMatchingFractional
      (fun i g => (x i g : ℝ))) :
    ∃ primal : Fin (Fintype.card (CommonLPVar A)) → ℚ,
      ∃ dual : Fin (Fintype.card (CommonLPRow A)) → ℚ,
        readCertificate
          (Fintype.card (CommonLPRow A))
          (Fintype.card (CommonLPVar A))
          (Lax109476Proofs.RamUniformSolver.solve
            (encodeProgram (program w x))) =
          some (.optimal primal dual) ∧
        IsValidCertificate (program w x)
          (.optimal primal dual) := by
  obtain ⟨primal, dual, hwords, hvalid⟩ :=
    solve_commonLP_optimal hA w x hw hx
  exact ⟨primal, dual, by
    simpa [hwords, readCertificate_encode], hvalid⟩

end RationalCommonLP
end FairDivision.FE.Hardness
