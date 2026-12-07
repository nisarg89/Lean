import Lax109476Proofs.RamUniformSolver
import Lax759944Proofs.ForwardRamToTM

/-!
# Exact rational LP solver on mathlib's Turing-machine model

This merely composes two independently proved public Lean results: the
Lax exact rational LP word-RAM solver and the Lax word-RAM-to-TM2 polynomial
simulation. The source theorem already supplies total correctness of its
encoded certificate on every rational LP. FE-specific input encoding and
output interpretation are separate obligations.
-/

namespace FairDivision.Optimization

open Lax109476.LinearProgram Lax109476.RationalEncoding
  Lax109476.RationalCertificates

/-- A single polynomial-time TM2 function returns a valid exact rational
certificate for every encoded finite rational linear program. -/
theorem exists_exact_turing_polynomial_time_lp_solver :
    ∃ solve : List ℕ → List ℕ,
      Lax759944.TuringPolytime.TuringPolytime solve ∧
      ∀ (m n : ℕ) (P : Program ℚ m n), ∃ certificate : Certificate m n,
        solve (encodeProgram P) = encodeCertificate certificate ∧
          IsValidCertificate P certificate := by
  obtain ⟨solve, hpoly, hcorrect⟩ :=
    Lax109476Proofs.RamUniformSolver.exists_exact_polynomial_time_solver
  exact ⟨solve,
    Lax759944Proofs.ForwardRamToTM.ramPolytime_to_turingPolytime hpoly,
    hcorrect⟩

end FairDivision.Optimization
