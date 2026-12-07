import ArithmeticPrograms.LinearProgramming.LaxReadSingletonRational
import Lax109476Proofs.RamReadBody

/-!
# Fixed scalar-rational read with its own count initialization

The one-element array reader first sets its private count register to one.
This makes each scalar parse independent of the previous vector count while
preserving chosen earlier query fields and represented rational arrays.


-/

set_option autoImplicit false

namespace FairDivision.Optimization.LaxReadSingletonWithInit

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476.RationalEncoding
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamReadBody

def readSingletonWithInit (name : String) : Com :=
  .seq (.assign "fe.one" (.lit 1))
    (LaxReadVectorFromRegister.readVectorFromRegister name "fe.one")

theorem readSingletonWithInit_spec_frame {k : ℕ}
    (B M : ℕ) (name : String) (q : ℚ) (rest : List ℕ)
    (fields : List String)
    (priorName : Fin k → String) (priorValue : Fin k → List ℚ)
    (h2 : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hwordsB : (encodeRational q ++ rest).length < B)
    (hwords : ∀ z ∈ encodeRational q ++ rest, z ≤ M)
    (hcountFrame : "fe.one" ∉
      (Lax109476Proofs.RamReadArray.readArray name).wvars)
    (hfieldFrame : ∀ f ∈ fields,
      f ∉ (readSingletonWithInit name).wvars)
    (harrayFrame : ∀ j : Fin k, ∀ s ∈ [".s", ".n", ".d"],
      priorName j ++ s ∉ (readSingletonWithInit name).warrs) :
    Spec B
      (fun σ =>
        (σ.arrs (name ++ ".s")).length = 1 ∧
        (σ.arrs (name ++ ".n")).length = 1 ∧
        (σ.arrs (name ++ ".d")).length = 1 ∧
        σ.inp = encodeRational q ++ rest ∧
        σ.vars "input.remaining" = (encodeRational q ++ rest).length ∧
        σ.vars "input.valid" = 1 ∧ σ.InpBounded B ∧
        (∀ j : Fin k, Represents (priorName j) (priorValue j) σ))
      (readSingletonWithInit name)
      (fun σ τ =>
        Represents name [q] τ ∧
        τ.inp = rest ∧
        τ.vars "input.remaining" = rest.length ∧
        τ.vars "input.valid" = 1 ∧ τ.InpBounded B ∧
        τ.vars "vec.n" = 1 ∧ τ.vars "fe.one" = 1 ∧
        (∀ f ∈ fields, τ.vars f = σ.vars f) ∧
        (∀ j : Fin k, Represents (priorName j) (priorValue j) τ))
      ((36 * M.size + 115) + 28) := by
  intro σ hσ
  rcases hσ with ⟨hs, hn, hd, hinput, hremaining, hvalid₀, hbounded, hprior⟩
  let σ₁ := σ.setVar "fe.one" 1
  have hassign : Run B (.assign "fe.one" (.lit 1)) σ σ₁ 2 :=
    Run.assign (evalB_lit (by omega))
  have hread := LaxReadSingletonRational.readSingleton_spec
    B M name "fe.one" q rest h2 hMB hM hwordsB hwords
    (by decide) hcountFrame
  obtain ⟨τ, hr, hrepr, hinp, hrem, hvalid,
      hbound, hvec, hone⟩ := hread σ₁
    ⟨hs, hn, hd, hinput,
      by simpa [σ₁] using hremaining,
      by simpa [σ₁] using hvalid₀,
      hassign.inpBounded hbounded,
      by simp [σ₁]⟩
  have hrun : Run B (readSingletonWithInit name) σ τ
      (2 + ((36 * M.size + 115) + 26)) := by
    simpa only [readSingletonWithInit] using hassign.seq hr
  refine ⟨τ, hrun.mono (by omega), hrepr, hinp, hrem, hvalid,
    hbound, hvec, hone, ?_, ?_⟩
  · intro f hf
    exact hrun.frame_var f (hfieldFrame f hf)
  · intro j
    exact represents_frame (priorName j) (priorValue j)
      (hprior j) hrun (harrayFrame j)

end FairDivision.Optimization.LaxReadSingletonWithInit
