import ArithmeticPrograms.LinearProgramming.LaxReadVectorFromRegister
import Lax109476Proofs.RamReadArray

/-!
# Total registered vector reader on arbitrary rational word triples

The imported array parser carries a validity bit and stores normalized
rationals even when the input uses unreduced triples.  This adapter retains
that total postcondition after assigning its runtime count register.


-/

set_option autoImplicit false

namespace FairDivision.Optimization.LaxReadVectorFromRegisterRaw

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamReadArray

theorem readVectorFromRegister_raw_spec {n : ℕ}
    (B M : ℕ) (name count : String) (xs : List ℕ) (v : ℕ)
    (h2 : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hnB : n < B) (hxB : xs.length < B) (hv : v ≤ 1)
    (hwords : ∀ z ∈ xs, z ≤ M)
    (hcount : count ≠ "vec.n")
    (hframe : count ∉
      (Lax109476Proofs.RamReadArray.readArray name).wvars) :
    Spec B
      (fun σ =>
        (σ.arrs (name ++ ".s")).length = n ∧
        (σ.arrs (name ++ ".n")).length = n ∧
        (σ.arrs (name ++ ".d")).length = n ∧
        σ.inp = xs ∧ σ.vars "input.remaining" = xs.length ∧
        σ.vars "input.valid" = v ∧ σ.InpBounded B ∧
        σ.vars count = n)
      (LaxReadVectorFromRegister.readVectorFromRegister name count)
      (fun _ τ =>
        Represents name (List.ofFn (values xs v n)) τ ∧
        τ.inp = xs.drop (3 * n) ∧
        τ.vars "input.remaining" = (xs.drop (3 * n)).length ∧
        τ.vars "input.valid" = flag xs v n ∧
        τ.InpBounded B ∧ τ.vars "vec.n" = n ∧
        τ.vars count = n)
      ((36 * M.size + 115) * n + 26) := by
  rintro σ ⟨hs, hn, hd, hin, hrem, hvalid, hbound, hcountVal⟩
  have heval : (Expr.var count).evalB B σ = some n := by
    simpa only [hcountVal] using
      (evalB_var (B := B) (σ := σ) (x := count)
        (by rw [hcountVal]; exact hnB))
  have hr₁ : Run B (.assign "vec.n" (.var count)) σ
      (σ.setVar "vec.n" n) 2 := Run.assign heval
  obtain ⟨τ, hr₂, hrep, hinp, hremaining,
      hflag, hbounded, hvec⟩ :=
    (Lax109476Proofs.RamReadArray.readArray_spec
      B M n v name xs h2 hMB hM hnB hxB hv hwords)
      (σ.setVar "vec.n" n)
      (by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hr₁.inpBounded hbound, ?_⟩
        · simpa only [Env.setVar] using hs
        · simpa only [Env.setVar] using hn
        · simpa only [Env.setVar] using hd
        · simpa only [Env.setVar] using hin
        · simpa [Env.setVar] using hrem
        · simpa [Env.setVar] using hvalid
        · simp [Env.setVar])
  have hcountFinal : τ.vars count = n :=
    (hr₂.frame_var count hframe).trans
      (by simpa [Env.setVar, hcount] using hcountVal)
  refine ⟨τ, ?_, hrep, hinp, hremaining,
    hflag, hbounded, hvec, hcountFinal⟩
  simpa only [LaxReadVectorFromRegister.readVectorFromRegister] using
    (hr₁.seq hr₂).mono (by omega)

/-- Any successful pure vector parse, including unreduced rational triples,
    has the same represented result as the fixed registered RAM reader. -/
theorem readVectorFromRegister_valid_spec {n : ℕ}
    (B M : ℕ) (name count : String)
    (xs rest : List ℕ) (x : Fin n → ℚ)
    (h2 : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hnB : n < B) (hxB : xs.length < B)
    (hwords : ∀ z ∈ xs, z ≤ M)
    (hdecode : Lax109476Proofs.WordDecoding.readVector n xs =
      some (x, rest))
    (hcount : count ≠ "vec.n")
    (hframe : count ∉
      (Lax109476Proofs.RamReadArray.readArray name).wvars) :
    Spec B
      (fun σ =>
        (σ.arrs (name ++ ".s")).length = n ∧
        (σ.arrs (name ++ ".n")).length = n ∧
        (σ.arrs (name ++ ".d")).length = n ∧
        σ.inp = xs ∧ σ.vars "input.remaining" = xs.length ∧
        σ.vars "input.valid" = 1 ∧ σ.InpBounded B ∧
        σ.vars count = n)
      (LaxReadVectorFromRegister.readVectorFromRegister name count)
      (fun _ τ =>
        Represents name (List.ofFn x) τ ∧
        τ.inp = rest ∧
        τ.vars "input.remaining" = rest.length ∧
        τ.vars "input.valid" = 1 ∧
        τ.InpBounded B ∧ τ.vars "vec.n" = n ∧
        τ.vars count = n)
      ((36 * M.size + 115) * n + 26) := by
  obtain ⟨hflag, hvalues, hrest⟩ :=
    Lax109476Proofs.RamReadArray.readVector_correct
      n xs x rest hdecode
  apply (readVectorFromRegister_raw_spec B M name count xs 1
    h2 hMB hM hnB hxB (by decide) hwords hcount hframe).post
  intro σ τ _ hτ
  rcases hτ with ⟨hrep, hin, hrem, hv, hbound, hvec, hcountVal⟩
  refine ⟨?_, ?_, ?_, ?_, hbound, hvec, hcountVal⟩
  · simpa only [hvalues] using hrep
  · simpa only [hrest] using hin
  · simpa only [hrest] using hrem
  · simpa only [hflag] using hv

end FairDivision.Optimization.LaxReadVectorFromRegisterRaw
