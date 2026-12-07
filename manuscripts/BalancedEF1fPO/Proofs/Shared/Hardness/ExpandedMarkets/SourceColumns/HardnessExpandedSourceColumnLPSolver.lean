import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLPFeasible
import ArithmeticPrograms.LinearProgramming.LaxCertificateDecoder
import Lax109476Proofs.RationalFeasibility
import Lax109476Proofs.Certificates
import Mathlib.Tactic

/-!
# One exact LP call for rational source-column completion

The actual rational LP solver word is decoded into a completed source
matrix.  The paper's allowed matching is needed only in the existence
proof for a feasible point; the decoder itself reads a solver certificate
and does not compute that matching.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SourceColumnLP

open Lax109476.LinearProgram Lax109476.RationalCertificates
open Lax109476.RationalEncoding
open FairDivision.Optimization.LaxCertificateDecoder
open RationalPathMove
open RationalColumnFill

/-- The column-completion matrix in the parsed actual solver reply. -/
noncomputable def solveColumn? {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) (M : ℚ) :
    Option (Fin n → Fin n → ℚ) :=
  let P := program allowed Y q M
  match readCertificate
      (Fintype.card (Constraint n))
      (Fintype.card (Variable n))
      (Lax109476Proofs.RamUniformSolver.solve
        (encodeProgram P)) with
  | some (.optimal z _) => some (completed z)
  | some (.unbounded z _) => some (completed z)
  | _ => none

/-- A feasible source-column point forces the actual solver word to
contain a valid rational completion. -/
theorem solveColumn_spec {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) (M : ℚ)
    (hfeasible : ∃ z : Fin (Fintype.card (Variable n)) → ℚ,
      PrimalFeasible (program allowed Y q M) z) :
    ∃ F : Fin n → Fin n → ℚ,
      solveColumn? allowed Y q M = some F ∧
      IsColumnStochasticRat F ∧
      SupportedOnRat (fun i g => allowed i g = true) F ∧
      (∀ i g, Y i g ≤ F i g) ∧
      (∑ i : Fin n, rowSurplusRat F i) ≤
        surplusBudget Y q ∧
      (∀ i, (∑ g : Fin n, q g * F i g) ≤
        (∑ g : Fin n, q g * Y i g) +
          M * selectedDeficit Y q) := by
  classical
  let P := program allowed Y q M
  obtain ⟨z₀, hz₀⟩ := hfeasible
  have hreal : IsFeasible (toReal P) :=
    ⟨realVector z₀,
      Lax109476Proofs.RationalFeasibility.cast_feasible
        P z₀ hz₀⟩
  obtain ⟨certificate, hwords, hvalid⟩ :=
    Lax109476Proofs.RamUniformSolver.correct
      (Fintype.card (Constraint n))
      (Fintype.card (Variable n)) P
  cases certificate with
  | optimal z dual =>
      have hout : solveColumn? allowed Y q M =
          some (completed z) := by
        simp [solveColumn?, P, hwords,
          readCertificate_encode]
      obtain ⟨hcol, hsupport, hmono,
        hbudget, hprice⟩ :=
        feasible_primal_completion allowed Y q M z hvalid.1
      exact ⟨completed z, hout, hcol, hsupport,
        hmono, hbudget, hprice⟩
  | infeasible dual =>
      have hcorrect :=
        Lax109476Proofs.Certificates.certificate_soundness
          (Fintype.card (Constraint n))
          (Fintype.card (Variable n)) P
          (.infeasible dual) hvalid
      exact False.elim (hcorrect hreal)
  | unbounded z direction =>
      have hout : solveColumn? allowed Y q M =
          some (completed z) := by
        simp [solveColumn?, P, hwords,
          readCertificate_encode]
      obtain ⟨hcol, hsupport, hmono,
        hbudget, hprice⟩ :=
        feasible_primal_completion allowed Y q M z hvalid.1
      exact ⟨completed z, hout, hcol, hsupport,
        hmono, hbudget, hprice⟩

/-- The manuscript's allowed matching establishes that the actual
column LP returns a rational source completion. -/
theorem solveColumn_of_matching {n : ℕ}
    (u : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ)
    (Y : Fin n → Fin n → ℚ)
    (f : Fin n → Fin n) (M : ℚ)
    (hYnonneg : ∀ i g, 0 ≤ Y i g)
    (hcol : ∀ g, (∑ i : Fin n, Y i g) ≤ 1)
    (hSupport : SupportedOnRat
      (fun i g => q g = 0 ∨ 0 < u i g) Y)
    (hfAllowed : ∀ g, q g = 0 ∨ 0 < u (f g) g)
    (hq0 : ∀ g, 0 ≤ q g)
    (hqM : ∀ g, q g ≤ M)
    (hM : 0 ≤ M) :
    ∃ F : Fin n → Fin n → ℚ,
      solveColumn? (sourceAllowedBool u q) Y q M = some F ∧
      IsColumnStochasticRat F ∧
      SupportedOnRat
        (fun i g => q g = 0 ∨ 0 < u i g) F ∧
      (∀ i g, Y i g ≤ F i g) ∧
      (∑ i : Fin n, rowSurplusRat F i) ≤
        surplusBudget Y q ∧
      (∀ i, (∑ g : Fin n, q g * F i g) ≤
        (∑ g : Fin n, q g * Y i g) +
          M * selectedDeficit Y q) := by
  have hfeasible := exists_feasible_of_matching
    u q Y f M hYnonneg hcol hSupport hfAllowed
    hq0 hqM hM
  obtain ⟨F, hsolve, hF, hsupportBool,
    hmono, hbudget, hprice⟩ :=
    solveColumn_spec (sourceAllowedBool u q)
      Y q M hfeasible
  have hsupport : SupportedOnRat
      (fun i g => q g = 0 ∨ 0 < u i g) F := by
    intro i g hentry
    exact (sourceAllowedBool_iff u q i g).1
      (hsupportBool i g hentry)
  exact ⟨F, hsolve, hF, hsupport,
    hmono, hbudget, hprice⟩

end SourceColumnLP
end FairDivision.FE.Hardness
