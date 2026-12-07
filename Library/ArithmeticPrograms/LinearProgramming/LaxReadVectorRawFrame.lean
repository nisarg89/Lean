import ArithmeticPrograms.LinearProgramming.LaxReadVectorFromRegisterRaw
import Lax109476Proofs.RamReadBody

/-!
# Framed raw vector reader for FE query fields

A successful pure vector parse is mirrored by the fixed IMP+ reader while
specified prior arrays and scalar metadata are preserved.  This reusable
adapter covers weights, approximate potentials, prices, and positive parts.


-/

set_option autoImplicit false

namespace FairDivision.Optimization.LaxReadVectorRawFrame

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamReadBody

theorem readVectorFromRegister_valid_spec_frame {n k : ℕ}
    (B M : ℕ) (name count : String)
    (xs rest : List ℕ) (x : Fin n → ℚ)
    (fields : List String)
    (priorName : Fin k → String) (priorValue : Fin k → List ℚ)
    (h2 : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hnB : n < B) (hxB : xs.length < B)
    (hwords : ∀ z ∈ xs, z ≤ M)
    (hdecode : Lax109476Proofs.WordDecoding.readVector n xs =
      some (x, rest))
    (hcount : count ≠ "vec.n")
    (hcountFrame : count ∉
      (Lax109476Proofs.RamReadArray.readArray name).wvars)
    (hfieldFrame : ∀ f ∈ fields,
      f ∉ (LaxReadVectorFromRegister.readVectorFromRegister name count).wvars)
    (harrayFrame : ∀ j : Fin k, ∀ s ∈ [".s", ".n", ".d"],
      priorName j ++ s ∉
        (LaxReadVectorFromRegister.readVectorFromRegister name count).warrs) :
    Spec B
      (fun σ =>
        (σ.arrs (name ++ ".s")).length = n ∧
        (σ.arrs (name ++ ".n")).length = n ∧
        (σ.arrs (name ++ ".d")).length = n ∧
        σ.inp = xs ∧ σ.vars "input.remaining" = xs.length ∧
        σ.vars "input.valid" = 1 ∧ σ.InpBounded B ∧
        σ.vars count = n ∧
        ∀ j : Fin k, Represents (priorName j) (priorValue j) σ)
      (LaxReadVectorFromRegister.readVectorFromRegister name count)
      (fun σ τ => Represents name (List.ofFn x) τ ∧
        τ.inp = rest ∧
        τ.vars "input.remaining" = rest.length ∧
        τ.vars "input.valid" = 1 ∧ τ.InpBounded B ∧
        τ.vars count = n ∧
        (∀ f ∈ fields, τ.vars f = σ.vars f) ∧
        ∀ j : Fin k, Represents (priorName j) (priorValue j) τ)
      ((36 * M.size + 115) * n + 26) := by
  rintro σ ⟨hs, hn, hd, hin, hrem, hvalid,
    hbound, hcountVal, hprior⟩
  obtain ⟨τ, hr, hnew, hinp, hremaining,
      hflag, hbounded, _, hcountValτ⟩ :=
    (LaxReadVectorFromRegisterRaw.readVectorFromRegister_valid_spec
      B M name count xs rest x h2 hMB hM hnB hxB hwords
      hdecode hcount hcountFrame)
      σ ⟨hs, hn, hd, hin, hrem, hvalid, hbound, hcountVal⟩
  refine ⟨τ, hr, hnew, hinp, hremaining,
    hflag, hbounded, hcountValτ, ?_, ?_⟩
  · intro f hf
    exact hr.frame_var f (hfieldFrame f hf)
  · intro j
    exact represents_frame (priorName j) (priorValue j)
      (hprior j) hr (harrayFrame j)

end FairDivision.Optimization.LaxReadVectorRawFrame
