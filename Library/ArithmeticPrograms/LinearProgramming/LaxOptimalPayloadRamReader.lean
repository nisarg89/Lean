import Lax109476Proofs.RamReadArray
import Lax109476Proofs.WordDecoding
import Mathlib.Data.List.OfFn

/-!
# Costed parser for a canonical rational certificate payload

After the optimal-outcome tag has been consumed, the Lax certificate contains
the primal vector followed by the dual vector. This leaf specializes the
imported costed rational-array reader to a canonical encoded vector and proves
that the represented output is exactly the original rational vector. Tag
handling and copying the resulting coordinates remain separate obligations.


-/

set_option autoImplicit false

namespace FairDivision.Optimization

open Lax109476.RationalEncoding
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

theorem readCanonicalRationalVector_spec {N : ℕ}
    (B M : ℕ) (a : String) (z : Fin N → ℚ)
    (hB : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hN : N < B) (hPayload : (encodeVector z).length < B)
    (hwords : ∀ u ∈ encodeVector z, u ≤ M) :
    Spec B
      (fun σ => Represents a (List.replicate N 0) σ ∧
        σ.inp = encodeVector z ∧
        σ.vars "input.remaining" = (encodeVector z).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B ∧ σ.vars "vec.n" = N)
      (Lax109476Proofs.RamReadArray.readLoop a)
      (fun _ τ => Represents a (List.ofFn z) τ ∧
        τ.inp = [] ∧ τ.vars "input.remaining" = 0 ∧
        τ.vars "input.valid" = 1 ∧
        τ.InpBounded B ∧ τ.vars "vec.n" = N)
      ((36 * M.size + 82) * N + 6) := by
  have hdecode : Lax109476Proofs.WordDecoding.readVector N
      (encodeVector z) = some (z, []) := by
    simpa using Lax109476Proofs.WordDecoding.readVector_encode N z []
  obtain ⟨hflag, hvalues, hdrop⟩ :=
    Lax109476Proofs.RamReadArray.readVector_correct N
      (encodeVector z) z [] hdecode
  apply (Lax109476Proofs.RamReadArray.readLoop_spec
    B M N 1 a (encodeVector z) hB hMB hM hN hPayload
    (by omega) hwords).post
  intro σ τ _ hτ
  simpa only [hflag, hvalues, hdrop, List.length_nil]
    using hτ

end FairDivision.Optimization
