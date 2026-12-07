import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedSupportCorrectionLPFeasible
import ArithmeticPrograms.LinearProgramming.LaxCertificateDecoder
import Lax109476Proofs.RationalFeasibility
import Lax109476Proofs.Certificates
import Mathlib.Tactic

/-!
# One exact LP call for a rational supported correction

The solver's encoded certificate is parsed with the shared certificate
decoder. A feasible correction precludes an infeasibility certificate;
both remaining certificate constructors contain a feasible primal
matrix. This makes the answer map explicit in terms of the solver word.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SupportCorrectionLP

open Lax109476.LinearProgram Lax109476.RationalCertificates
open Lax109476.RationalEncoding
open FairDivision.Optimization.LaxCertificateDecoder
open RationalPathMove

/-- A single rational LP solver word, parsed into the correction's
matrix entries. -/
noncomputable def solveCorrection? {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (Y : Fin n → Fin n → ℚ) (budget : ℚ) :
    Option (Fin n → Fin n → ℚ) :=
  let P := program allowed Y budget
  match readCertificate
      (Fintype.card (Constraint n))
      (Fintype.card (Variable n))
      (Lax109476Proofs.RamUniformSolver.solve
        (encodeProgram P)) with
  | some (.optimal x _) => some (corrected x)
  | some (.unbounded x _) => some (corrected x)
  | _ => none

/-- A rational feasible matrix witness makes the actual exact solver
reply decode to a rational supported correction. -/
theorem solveCorrection_spec {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (Y : Fin n → Fin n → ℚ) (budget : ℚ)
    (hfeasible : ∃ Z : Fin n → Fin n → ℚ,
      IsColumnStochasticRat Z ∧
      (∀ i, rowMassRat Z i = 1) ∧
      SupportedOnRat (fun i g => allowed i g = true) Z ∧
      (∑ i : Fin n, ∑ g : Fin n,
        |Z i g - Y i g|) ≤ budget) :
    ∃ Z : Fin n → Fin n → ℚ,
      solveCorrection? allowed Y budget = some Z ∧
      IsColumnStochasticRat Z ∧
      (∀ i, rowMassRat Z i = 1) ∧
      SupportedOnRat (fun i g => allowed i g = true) Z ∧
      (∑ i : Fin n, ∑ g : Fin n,
        |Z i g - Y i g|) ≤ budget := by
  classical
  let P := program allowed Y budget
  obtain ⟨Z₀, hZ₀, hrows₀, hsupport₀, hbudget₀⟩ := hfeasible
  have hprimal : PrimalFeasible P (pack Y Z₀) :=
    pack_primalFeasible allowed Y Z₀ budget
      hZ₀ hrows₀ hsupport₀ hbudget₀
  have hreal : IsFeasible (toReal P) :=
    ⟨realVector (pack Y Z₀),
      Lax109476Proofs.RationalFeasibility.cast_feasible
        P (pack Y Z₀) hprimal⟩
  obtain ⟨certificate, hwords, hvalid⟩ :=
    Lax109476Proofs.RamUniformSolver.correct
      (Fintype.card (Constraint n))
      (Fintype.card (Variable n)) P
  cases certificate with
  | optimal x dual =>
      have hout : solveCorrection? allowed Y budget =
          some (corrected x) := by
        simp [solveCorrection?, P, hwords,
          readCertificate_encode]
      obtain ⟨hcol, hrow, hsupport, hdistance⟩ :=
        corrected_of_primalFeasible allowed Y budget x hvalid.1
      exact ⟨corrected x, hout, hcol, hrow,
        hsupport, hdistance⟩
  | infeasible dual =>
      have hcorrect :=
        Lax109476Proofs.Certificates.certificate_soundness
          (Fintype.card (Constraint n))
          (Fintype.card (Variable n)) P
          (.infeasible dual) hvalid
      exact False.elim (hcorrect hreal)
  | unbounded x direction =>
      have hout : solveCorrection? allowed Y budget =
          some (corrected x) := by
        simp [solveCorrection?, P, hwords,
          readCertificate_encode]
      obtain ⟨hcol, hrow, hsupport, hdistance⟩ :=
        corrected_of_primalFeasible allowed Y budget x hvalid.1
      exact ⟨corrected x, hout, hcol, hrow,
        hsupport, hdistance⟩

end SupportCorrectionLP
end FairDivision.FE.Hardness
