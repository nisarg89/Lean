import ArithmeticPrograms.LinearProgramming.LaxReadSingletonRaw
import Lax109476Proofs.RamReadBody

/-!
# Framed raw singleton reader for FE scalar fields

One successful pure rational parse is mirrored by the fixed IMP+ reader,
while previously represented arrays and metadata fields are preserved.  This
avoids repeating a large memory-frame proof for rho, M₀, and lambda.


-/

set_option autoImplicit false

namespace FairDivision.Optimization.LaxReadSingletonRawFrame

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamReadBody

theorem readSingletonWithInit_valid_spec_frame {k : ℕ}
    (B M : ℕ) (name : String) (xs rest : List ℕ) (q : ℚ)
    (fields : List String)
    (priorName : Fin k → String) (priorValue : Fin k → List ℚ)
    (h2 : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hxB : xs.length < B) (hwords : ∀ z ∈ xs, z ≤ M)
    (hdecode : Lax109476Proofs.WordDecoding.readRational xs =
      some (q, rest))
    (hframe : "fe.one" ∉
      (Lax109476Proofs.RamReadArray.readArray name).wvars)
    (hfieldFrame : ∀ f ∈ fields,
      f ∉ (LaxReadSingletonWithInit.readSingletonWithInit name).wvars)
    (harrayFrame : ∀ j : Fin k, ∀ s ∈ [".s", ".n", ".d"],
      priorName j ++ s ∉
        (LaxReadSingletonWithInit.readSingletonWithInit name).warrs) :
    Spec B
      (fun σ =>
        (σ.arrs (name ++ ".s")).length = 1 ∧
        (σ.arrs (name ++ ".n")).length = 1 ∧
        (σ.arrs (name ++ ".d")).length = 1 ∧
        σ.inp = xs ∧ σ.vars "input.remaining" = xs.length ∧
        σ.vars "input.valid" = 1 ∧ σ.InpBounded B ∧
        ∀ j : Fin k, Represents (priorName j) (priorValue j) σ)
      (LaxReadSingletonWithInit.readSingletonWithInit name)
      (fun σ τ => Represents name [q] τ ∧
        τ.inp = rest ∧
        τ.vars "input.remaining" = rest.length ∧
        τ.vars "input.valid" = 1 ∧ τ.InpBounded B ∧
        (∀ f ∈ fields, τ.vars f = σ.vars f) ∧
        ∀ j : Fin k, Represents (priorName j) (priorValue j) τ)
      ((36 * M.size + 115) + 28) := by
  rintro σ ⟨hs, hn, hd, hin, hrem, hvalid, hbound, hprior⟩
  obtain ⟨τ, hr, hnew, hinp, hremaining,
      hflag, hbounded, _, _⟩ :=
    (LaxReadSingletonRaw.readSingletonWithInit_valid_spec
      B M name xs rest q h2 hMB hM hxB hwords hdecode hframe)
      σ ⟨hs, hn, hd, hin, hrem, hvalid, hbound⟩
  refine ⟨τ, hr, hnew, hinp, hremaining,
    hflag, hbounded, ?_, ?_⟩
  · intro f hf
    exact hr.frame_var f (hfieldFrame f hf)
  · intro j
    exact represents_frame (priorName j) (priorValue j)
      (hprior j) hr (harrayFrame j)

end FairDivision.Optimization.LaxReadSingletonRawFrame
