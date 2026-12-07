import ArithmeticPrograms.LinearProgramming.LaxOptimalCertificateFlatPayload

/-!
# Costed exact parse of a Lax optimal-certificate tape

The imported LP solver's optimal output is already a canonical encoded
certificate. This wrapper identifies its actual tape with the costed tag and
vector reader. The parsed array contains primal coordinates first and dual
coordinates second, both in the registered `Fin` order.


-/

set_option autoImplicit false

namespace FairDivision.Optimization

open Lax109476.RationalEncoding Lax109476.RationalCertificates
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

theorem readOptimalCertificate_spec {R S : ℕ}
    (B M : ℕ) (a : String)
    (u : Fin S → ℚ) (dual : Fin R → ℚ)
    (hB : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hN : S + R < B)
    (hInput : (encodeCertificate (Certificate.optimal u dual)).length < B)
    (hwords : ∀ z ∈ encodeVector (flatOptimalPayload u dual), z ≤ M) :
    Spec B
      (fun σ => Represents a (List.replicate (S + R) 0) σ ∧
        σ.inp = encodeCertificate (Certificate.optimal u dual) ∧
        σ.vars "input.remaining" =
          (encodeCertificate (Certificate.optimal u dual)).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B ∧ σ.vars "vec.n" = S + R)
      (readOptimalTagAndVector a)
      (fun _ τ => Represents a
          (List.ofFn (flatOptimalPayload u dual)) τ ∧
        τ.inp = [] ∧ τ.vars "input.remaining" = 0 ∧
        τ.vars "input.valid" = 1 ∧
        τ.InpBounded B ∧ τ.vars "vec.n" = S + R)
      ((36 * M.size + 82) * (S + R) + 15) := by
  simpa only [encodeOptimalCertificate_flat] using
    (readOptimalTagAndVector_spec B M a
      (flatOptimalPayload u dual) hB hMB hM hN
      (by simpa only [encodeOptimalCertificate_flat] using hInput)
      hwords)

end FairDivision.Optimization
