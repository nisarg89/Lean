import ArithmeticPrograms.LinearProgramming.LaxReadSingletonWithInit
import ArithmeticPrograms.LinearProgramming.LaxReadVectorFromRegisterRaw

/-!
# Total singleton rational reader with a private one-register

The same fixed command used for the FE scalar fields accepts arbitrary raw
triples.  Its represented rational is the imported `safeValue`; failure is
recorded by `flag` and never revived by a later field.


-/

set_option autoImplicit false

namespace FairDivision.Optimization.LaxReadSingletonRaw

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamReadArray

theorem singleton_values (xs : List ℕ) (v : ℕ) :
    List.ofFn (values xs v 1) =
      [Lax109476Proofs.RamReadFraction.safeValue xs v] := by
  simp [values, flag, List.ofFn_succ]

theorem singleton_flag (xs : List ℕ) (v : ℕ) :
    flag xs v 1 =
      if Lax109476Proofs.WordDecoding.readRational xs = none then 0 else v := by
  simp [flag]

theorem readSingletonWithInit_raw_spec
    (B M : ℕ) (name : String) (xs : List ℕ) (v : ℕ)
    (h2 : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hxB : xs.length < B) (hv : v ≤ 1)
    (hwords : ∀ z ∈ xs, z ≤ M)
    (hframe : "fe.one" ∉
      (Lax109476Proofs.RamReadArray.readArray name).wvars) :
    Spec B
      (fun σ =>
        (σ.arrs (name ++ ".s")).length = 1 ∧
        (σ.arrs (name ++ ".n")).length = 1 ∧
        (σ.arrs (name ++ ".d")).length = 1 ∧
        σ.inp = xs ∧ σ.vars "input.remaining" = xs.length ∧
        σ.vars "input.valid" = v ∧ σ.InpBounded B)
      (LaxReadSingletonWithInit.readSingletonWithInit name)
      (fun _ τ =>
        Represents name (List.ofFn (values xs v 1)) τ ∧
        τ.inp = xs.drop 3 ∧
        τ.vars "input.remaining" = (xs.drop 3).length ∧
        τ.vars "input.valid" = flag xs v 1 ∧
        τ.InpBounded B ∧ τ.vars "vec.n" = 1 ∧
        τ.vars "fe.one" = 1)
      ((36 * M.size + 115) + 28) := by
  rintro σ ⟨hs, hn, hd, hin, hrem, hvalid, hbound⟩
  have hr₁ : Run B (.assign "fe.one" (.lit 1)) σ
      (σ.setVar "fe.one" 1) 2 :=
    Run.assign (evalB_lit (by omega))
  obtain ⟨τ, hr₂, hrep, hinp, hremaining,
      hflag, hbounded, hvec, hone⟩ :=
    (LaxReadVectorFromRegisterRaw.readVectorFromRegister_raw_spec (n := 1)
      B M name "fe.one" xs v h2 hMB hM
      (by omega) hxB hv hwords (by decide) hframe)
      (σ.setVar "fe.one" 1)
      ⟨hs, hn, hd, hin,
        by simpa [Env.setVar] using hrem,
        by simpa [Env.setVar] using hvalid,
        hr₁.inpBounded hbound,
        by simp [Env.setVar]⟩
  have hrun : Run B (LaxReadSingletonWithInit.readSingletonWithInit name) σ τ
      ((36 * M.size + 115) + 28) := by
    simpa only [LaxReadSingletonWithInit.readSingletonWithInit] using
      (hr₁.seq hr₂).mono
        (show 2 + ((36 * M.size + 115) * 1 + 26) ≤
          (36 * M.size + 115) + 28 by omega)
  exact ⟨τ, hrun, hrep, hinp, hremaining, hflag, hbounded, hvec, hone⟩

/-- A successful pure raw triple is read as its rational value, even if the
    numerator and denominator are not in lowest terms. -/
theorem readSingletonWithInit_valid_spec
    (B M : ℕ) (name : String) (xs rest : List ℕ) (q : ℚ)
    (h2 : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hxB : xs.length < B) (hwords : ∀ z ∈ xs, z ≤ M)
    (hdecode : Lax109476Proofs.WordDecoding.readRational xs =
      some (q, rest))
    (hframe : "fe.one" ∉
      (Lax109476Proofs.RamReadArray.readArray name).wvars) :
    Spec B
      (fun σ =>
        (σ.arrs (name ++ ".s")).length = 1 ∧
        (σ.arrs (name ++ ".n")).length = 1 ∧
        (σ.arrs (name ++ ".d")).length = 1 ∧
        σ.inp = xs ∧ σ.vars "input.remaining" = xs.length ∧
        σ.vars "input.valid" = 1 ∧ σ.InpBounded B)
      (LaxReadSingletonWithInit.readSingletonWithInit name)
      (fun _ τ =>
        Represents name [q] τ ∧ τ.inp = rest ∧
        τ.vars "input.remaining" = rest.length ∧
        τ.vars "input.valid" = 1 ∧ τ.InpBounded B ∧
        τ.vars "vec.n" = 1 ∧ τ.vars "fe.one" = 1)
      ((36 * M.size + 115) + 28) := by
  have hvec : Lax109476Proofs.WordDecoding.readVector 1 xs =
      some (Fin.cons q (0 : Fin 0 → ℚ), rest) := by
    simp [Lax109476Proofs.WordDecoding.readVector, hdecode]
  obtain ⟨hflag, hvalues, hrest⟩ :=
    Lax109476Proofs.RamReadArray.readVector_correct
      1 xs (Fin.cons q (0 : Fin 0 → ℚ)) rest hvec
  apply (readSingletonWithInit_raw_spec B M name xs 1
    h2 hMB hM hxB (by decide) hwords hframe).post
  intro σ τ _ hτ
  rcases hτ with ⟨hrep, hin, hrem, hv, hbound, hvecN, hone⟩
  refine ⟨?_, ?_, ?_, ?_, hbound, hvecN, hone⟩
  · simpa [hvalues, List.ofFn_cons] using hrep
  · simpa only [hrest] using hin
  · simpa only [hrest] using hrem
  · simpa only [hflag] using hv

end FairDivision.Optimization.LaxReadSingletonRaw
