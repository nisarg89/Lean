import ArithmeticPrograms.LinearProgramming.LaxReadVectorFromRegisterRaw
import Lax109476Proofs.RamReadArray

/-!
# Total sequential raw vector reader

This is the reusable malformed-input composition for the two FE vector
blocks. The second loop executes for its declared count even after the first
one clears validity. The final flag is the imported nested `flag`, and the
physical suffix is the nested fixed-length drop.


-/

set_option autoImplicit false

namespace FairDivision.Optimization.LaxReadTwoVectorsRawTotal

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamReadArray

private def cost (M n : ℕ) : ℕ :=
  (36 * M.size + 115) * n + 26

private def firstRest (xs : List ℕ) (n : ℕ) := xs.drop (3 * n)
private def finalRest (xs : List ℕ) (n₁ n₂ : ℕ) :=
  (firstRest xs n₁).drop (3 * n₂)
private def finalFlag (xs : List ℕ) (v n₁ n₂ : ℕ) :=
  flag (firstRest xs n₁) (flag xs v n₁) n₂

theorem readTwoVectors_raw_total_spec
    (B M n₁ n₂ v : ℕ) (xs : List ℕ)
    (name₁ count₁ name₂ count₂ : String)
    (h2 : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hn₁B : n₁ < B) (hn₂B : n₂ < B)
    (hxB : xs.length < B) (hv : v ≤ 1)
    (hwords : ∀ z ∈ xs, z ≤ M)
    (hcount₁ : count₁ ≠ "vec.n")
    (hcount₂ : count₂ ≠ "vec.n")
    (hframe₁ : count₁ ∉
      (Lax109476Proofs.RamReadArray.readArray name₁).wvars)
    (hframe₂ : count₂ ∉
      (Lax109476Proofs.RamReadArray.readArray name₂).wvars)
    (hsecondCount : count₂ ∉
      (LaxReadVectorFromRegister.readVectorFromRegister name₁ count₁).wvars)
    (hfirstCount : count₁ ∉
      (LaxReadVectorFromRegister.readVectorFromRegister name₂ count₂).wvars)
    (hsecondArray : ∀ s ∈ [".s", ".n", ".d"],
      name₂ ++ s ∉
        (LaxReadVectorFromRegister.readVectorFromRegister name₁ count₁).warrs) :
    Spec B
      (fun σ =>
        (σ.arrs (name₁ ++ ".s")).length = n₁ ∧
        (σ.arrs (name₁ ++ ".n")).length = n₁ ∧
        (σ.arrs (name₁ ++ ".d")).length = n₁ ∧
        (σ.arrs (name₂ ++ ".s")).length = n₂ ∧
        (σ.arrs (name₂ ++ ".n")).length = n₂ ∧
        (σ.arrs (name₂ ++ ".d")).length = n₂ ∧
        σ.inp = xs ∧ σ.vars "input.remaining" = xs.length ∧
        σ.vars "input.valid" = v ∧ σ.InpBounded B ∧
        σ.vars count₁ = n₁ ∧ σ.vars count₂ = n₂)
      (.seq
        (LaxReadVectorFromRegister.readVectorFromRegister name₁ count₁)
        (LaxReadVectorFromRegister.readVectorFromRegister name₂ count₂))
      (fun _ τ =>
        τ.inp = finalRest xs n₁ n₂ ∧
        τ.vars "input.remaining" = (finalRest xs n₁ n₂).length ∧
        τ.vars "input.valid" = finalFlag xs v n₁ n₂ ∧
        τ.InpBounded B ∧ τ.vars count₁ = n₁ ∧
        τ.vars count₂ = n₂)
      (cost M n₁ + cost M n₂) := by
  rintro σ ⟨h₁s, h₁n, h₁d, h₂s, h₂n, h₂d,
    hin, hrem, hvalid, hbound, hc₁, hc₂⟩
  obtain ⟨τ₁, hr₁, _, hin₁, hrem₁, hvalid₁,
      hbound₁, _, hc₁τ⟩ :=
    (LaxReadVectorFromRegisterRaw.readVectorFromRegister_raw_spec
      B M name₁ count₁ xs v h2 hMB hM hn₁B hxB hv
      hwords hcount₁ hframe₁)
      σ ⟨h₁s, h₁n, h₁d, hin, hrem, hvalid,
        hbound, hc₁⟩
  have hrestB : (firstRest xs n₁).length < B := by
    simp [firstRest, List.length_drop]
    omega
  have hrestWords : ∀ z ∈ firstRest xs n₁, z ≤ M := by
    intro z hz
    exact hwords z (List.mem_of_mem_drop hz)
  have hflagBound : flag xs v n₁ ≤ 1 :=
    flag_le_one xs v n₁ hv
  have hc₂τ : τ₁.vars count₂ = n₂ :=
    (hr₁.frame_var count₂ hsecondCount).trans hc₂
  obtain ⟨τ₂, hr₂, _, hin₂, hrem₂, hvalid₂,
      hbound₂, _, hc₂υ⟩ :=
    (LaxReadVectorFromRegisterRaw.readVectorFromRegister_raw_spec
      B M name₂ count₂ (firstRest xs n₁) (flag xs v n₁)
      h2 hMB hM hn₂B hrestB hflagBound
      hrestWords hcount₂ hframe₂)
      τ₁ ⟨by rw [hr₁.frame_arr _ (hsecondArray ".s" (by simp))]; exact h₂s,
        by rw [hr₁.frame_arr _ (hsecondArray ".n" (by simp))]; exact h₂n,
        by rw [hr₁.frame_arr _ (hsecondArray ".d" (by simp))]; exact h₂d,
        by simpa [firstRest] using hin₁,
        by simpa [firstRest] using hrem₁,
        hvalid₁, hbound₁, hc₂τ⟩
  have hc₁υ : τ₂.vars count₁ = n₁ :=
    (hr₂.frame_var count₁ hfirstCount).trans hc₁τ
  refine ⟨τ₂, by simpa [cost] using hr₁.seq hr₂,
    by simpa [finalRest, firstRest] using hin₂,
    by simpa [finalRest, firstRest] using hrem₂,
    by simpa [finalFlag, firstRest] using hvalid₂,
    hbound₂, hc₁υ, hc₂υ⟩

end FairDivision.Optimization.LaxReadTwoVectorsRawTotal
