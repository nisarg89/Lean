import ArithmeticPrograms.LinearProgramming.LaxExactLPRuntime
import Lax218471.PolynomialTime

/-!
# Public LP solver in the reusable TM2 composition interface

This unfolds two definitions of the same mathlib TM2 polynomial-time
predicate. It does not add a computational-model assumption.
-/

namespace FairDivision.Optimization

open Lax109476.LinearProgram Lax109476.RationalEncoding
  Lax109476.RationalCertificates

/-- The published exact rational LP solver has precisely the polynomial-time
interface accepted by the public black-box subroutine composition theorem. -/
theorem exists_exact_composable_lp_solver :
    ∃ solve : List ℕ → List ℕ,
      Lax218471.PolynomialTime.Polytime
        Lax759944.BinaryWordEncoding.encode
        Lax759944.BinaryWordEncoding.encode solve ∧
      ∀ (m n : ℕ) (P : Program ℚ m n), ∃ certificate : Certificate m n,
        solve (encodeProgram P) = encodeCertificate certificate ∧
          IsValidCertificate P certificate := by
  obtain ⟨solve, hpoly, hcorrect⟩ :=
    exists_exact_turing_polynomial_time_lp_solver
  exact ⟨solve, hpoly, hcorrect⟩

end FairDivision.Optimization
