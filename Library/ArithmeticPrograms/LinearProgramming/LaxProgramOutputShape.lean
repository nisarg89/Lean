import Lax109476Proofs.WordDecoding
import Lax109476Proofs.RamReadMatrix
import Lax109476Proofs.RamWriteVector

/-!
# Three-vector output shape for exact rational LP input

Lax's whole-program encoding is exactly two dimension words followed by
the row-major matrix vector, right-hand-side vector, and cost vector.
Its existing costed rational-vector writer can therefore be applied three
times once those arrays are represented in a machine state.

This mathematical shape leaf is
-/

set_option autoImplicit false

namespace FairDivision.Optimization

open Lax109476.LinearProgram
open Lax109476.RationalEncoding

theorem encodeProgram_three_vectors {r s : ℕ}
    (P : Program ℚ r s) :
    encodeProgram P =
      [r, s] ++
        encodeVector
          (fun k : Fin (r * s) => P.A k.divNat k.modNat) ++
        encodeVector P.b ++ encodeVector P.c := by
  rw [Lax109476Proofs.WordDecoding.encodeProgram_rows,
    Lax109476Proofs.RamReadMatrix.encodeRows_flat]
  rfl

end FairDivision.Optimization
