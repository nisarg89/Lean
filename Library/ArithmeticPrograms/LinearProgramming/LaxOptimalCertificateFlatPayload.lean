import ArithmeticPrograms.LinearProgramming.LaxOptimalTagRamReader
import Lax109476.RationalEncoding
import Mathlib.Data.List.OfFn

/-!
# Optimal LP certificate as one rational payload

The Lax optimal certificate is a literal zero tag followed by primal and
dual rational blocks. Reading both blocks in one costed loop requires only
the canonical concatenated `Fin` vector below.


-/

set_option autoImplicit false

namespace FairDivision.Optimization

open Lax109476.RationalEncoding Lax109476.RationalCertificates

def flatOptimalPayload {r s : ℕ}
    (x : Fin s → ℚ) (y : Fin r → ℚ) : Fin (s + r) → ℚ :=
  Fin.addCases x y

theorem encodeOptimalCertificate_flat {r s : ℕ}
    (x : Fin s → ℚ) (y : Fin r → ℚ) :
    encodeCertificate (Certificate.optimal x y) =
      0 :: encodeVector (flatOptimalPayload x y) := by
  have hPayload : List.ofFn (flatOptimalPayload x y)=List.ofFn x++List.ofFn y :=
    List.ofFn_fin_append x y
  simp only [encodeCertificate,encodeVector,hPayload,List.flatMap_append,
    List.cons_append,List.nil_append]

end FairDivision.Optimization
