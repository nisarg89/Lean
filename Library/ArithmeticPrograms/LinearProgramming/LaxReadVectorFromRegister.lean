import Lax109476Proofs.RamReadArray
import Lax808846Proofs.Tactic

/-!
# Costed rational-vector reader with a runtime register count

Lax's exact vector reader uses `vec.n` as its loop limit. This small
adapter assigns that limit from any preserved dimension register, then
reads one canonical rational vector. It is a fixed IMP+ command and
charges only two extra instructions beyond the imported reader.


-/

set_option autoImplicit false

namespace FairDivision.Optimization.LaxReadVectorFromRegister

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476.RationalEncoding
open Lax109476Proofs.RamRationalArrays

def readVectorFromRegister (name count : String) : Com :=
  .seq (.assign "vec.n" (.var count))
    (Lax109476Proofs.RamReadArray.readArray name)

theorem readVectorFromRegister_spec {n : ℕ}
    (B M : ℕ) (name count : String)
    (x : Fin n → ℚ) (rest : List ℕ)
    (h2 : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hnB : n < B)
    (hwordsB : (encodeVector x ++ rest).length < B)
    (hwords : ∀ z ∈ encodeVector x ++ rest, z ≤ M)
    (hcount : count ≠ "vec.n")
    (hframe : count ∉
      (Lax109476Proofs.RamReadArray.readArray name).wvars) :
    Spec B
      (fun σ =>
        (σ.arrs (name ++ ".s")).length = n ∧
        (σ.arrs (name ++ ".n")).length = n ∧
        (σ.arrs (name ++ ".d")).length = n ∧
        σ.inp = encodeVector x ++ rest ∧
        σ.vars "input.remaining" = (encodeVector x ++ rest).length ∧
        σ.vars "input.valid" = 1 ∧ σ.InpBounded B ∧
        σ.vars count = n)
      (readVectorFromRegister name count)
      (fun _ τ =>
        Represents name (List.ofFn x) τ ∧
        τ.inp = rest ∧
        τ.vars "input.remaining" = rest.length ∧
        τ.vars "input.valid" = 1 ∧ τ.InpBounded B ∧
        τ.vars "vec.n" = n ∧ τ.vars count = n)
      ((36 * M.size + 115) * n + 26) := by
  rintro σ ⟨hAs, hAn, hAd, hinp, hrem,
    hvalid, hbound, hcountValue⟩
  have heval : (Expr.var count).evalB B σ = some n := by
    simpa only [hcountValue] using
      (evalB_var (B := B) (σ := σ) (x := count)
        (by rw [hcountValue]; exact hnB))
  have hassign : Run B (.assign "vec.n" (.var count)) σ
      (σ.setVar "vec.n" n) 2 := by
    simpa only [Expr.size] using Run.assign (x := "vec.n") heval
  let τ := σ.setVar "vec.n" n
  have hreader := Lax109476Proofs.RamReadArray.readArray_valid_spec
    B M n name (encodeVector x ++ rest) x rest
    h2 hMB hM hnB hwordsB hwords
    (Lax109476Proofs.WordDecoding.readVector_encode n x rest)
  have hτbound : τ.InpBounded B := hassign.inpBounded hbound
  obtain ⟨υ, hrun, hrepr, hυinp, hυrem, hυvalid,
    hυbound, hυcount⟩ := hreader τ (by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hτbound, ?_⟩
      · simpa only [τ, Env.setVar] using hAs
      · simpa only [τ, Env.setVar] using hAn
      · simpa only [τ, Env.setVar] using hAd
      · simpa only [τ, Env.setVar] using hinp
      · simpa [τ, Env.setVar] using hrem
      · simpa [τ, Env.setVar] using hvalid
      · simp [τ, Env.setVar])
  have hυfield : υ.vars count = n := by
    have hf := hrun.frame_var count hframe
    exact hf.trans (by simpa [τ, Env.setVar, hcount] using hcountValue)
  refine ⟨υ, ?_, hrepr, hυinp, hυrem,
    hυvalid, hυbound, hυcount, hυfield⟩
  simpa only [readVectorFromRegister, τ] using
    (hassign.seq hrun).mono
      (K' := (36 * M.size + 115) * n + 26) (by omega)

end FairDivision.Optimization.LaxReadVectorFromRegister
