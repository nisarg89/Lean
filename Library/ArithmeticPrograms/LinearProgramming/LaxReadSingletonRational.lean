import ArithmeticPrograms.LinearProgramming.LaxReadVectorFromRegister
import Lax109476Proofs.WordDecoding

/-!
# Read one rational through the imported vector reader

The FE query has three scalar rationals between two vector blocks.  Treating
each scalar as a one-element vector makes its persistent machine representation
the same triple of arrays as every other rational input.  A single register
with value one supplies the vector-reader count.


-/

set_option autoImplicit false

namespace FairDivision.Optimization.LaxReadSingletonRational

open Lax109476.RationalEncoding
open Lax109476Proofs.RamRationalArrays
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def singleton (q : ℚ) : Fin 1 → ℚ := fun _ => q

theorem encode_singleton (q : ℚ) :
    encodeVector (singleton q) = encodeRational q := by
  simp [singleton, encodeVector, List.ofFn_succ]

theorem readSingleton_spec
    (B M : ℕ) (name count : String)
    (q : ℚ) (rest : List ℕ)
    (h2 : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hwordsB : (encodeRational q ++ rest).length < B)
    (hwords : ∀ z ∈ encodeRational q ++ rest, z ≤ M)
    (hcount : count ≠ "vec.n")
    (hframe : count ∉
      (Lax109476Proofs.RamReadArray.readArray name).wvars) :
    Spec B
      (fun σ =>
        (σ.arrs (name ++ ".s")).length = 1 ∧
        (σ.arrs (name ++ ".n")).length = 1 ∧
        (σ.arrs (name ++ ".d")).length = 1 ∧
        σ.inp = encodeRational q ++ rest ∧
        σ.vars "input.remaining" = (encodeRational q ++ rest).length ∧
        σ.vars "input.valid" = 1 ∧ σ.InpBounded B ∧
        σ.vars count = 1)
      (LaxReadVectorFromRegister.readVectorFromRegister name count)
      (fun _ τ =>
        Represents name [q] τ ∧
        τ.inp = rest ∧
        τ.vars "input.remaining" = rest.length ∧
        τ.vars "input.valid" = 1 ∧ τ.InpBounded B ∧
        τ.vars "vec.n" = 1 ∧ τ.vars count = 1)
      ((36 * M.size + 115) + 26) := by
  have hs := LaxReadVectorFromRegister.readVectorFromRegister_spec
    B M name count (singleton q) rest
    h2 hMB hM (by omega)
    (by simpa [encode_singleton] using hwordsB)
    (by simpa [encode_singleton] using hwords)
    hcount hframe
  simpa [encode_singleton, singleton, List.ofFn_succ] using hs

end FairDivision.Optimization.LaxReadSingletonRational
