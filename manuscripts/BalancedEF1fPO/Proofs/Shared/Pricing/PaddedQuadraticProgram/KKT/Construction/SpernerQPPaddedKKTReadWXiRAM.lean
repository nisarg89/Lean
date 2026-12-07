import ArithmeticPrograms.LinearProgramming.LaxReadVectorFromRegister
import Lax109476Proofs.RamReadBody

/-!
# Costed FE weight and approximate-potential vector reads

Both vectors have the header's agent dimension.  The second read preserves
the first represented array, and both preserve n and m for later fields.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTReadWXiRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476.RationalEncoding
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamReadBody
open FairDivision.Optimization

def readWXi : Com :=
  .seq (LaxReadVectorFromRegister.readVectorFromRegister "fe.w" "fe.n")
    (LaxReadVectorFromRegister.readVectorFromRegister "fe.xi" "fe.n")

theorem readWXi_spec {n : ℕ}
    (B M m : ℕ) (w xi : Fin n → ℚ) (rest : List ℕ)
    (h2 : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hnB : n < B) (hmB : m < B)
    (hwordsB : (encodeVector w ++ encodeVector xi ++ rest).length < B)
    (hwords : ∀ z ∈ encodeVector w ++ encodeVector xi ++ rest, z ≤ M) :
    Spec B
      (fun σ =>
        (σ.arrs "fe.w.s").length = n ∧
        (σ.arrs "fe.w.n").length = n ∧
        (σ.arrs "fe.w.d").length = n ∧
        (σ.arrs "fe.xi.s").length = n ∧
        (σ.arrs "fe.xi.n").length = n ∧
        (σ.arrs "fe.xi.d").length = n ∧
        σ.inp = encodeVector w ++ encodeVector xi ++ rest ∧
        σ.vars "input.remaining" =
          (encodeVector w ++ encodeVector xi ++ rest).length ∧
        σ.vars "input.valid" = 1 ∧ σ.InpBounded B ∧
        σ.vars "fe.n" = n ∧ σ.vars "fe.m" = m)
      readWXi
      (fun _ τ =>
        Represents "fe.w" (List.ofFn w) τ ∧
        Represents "fe.xi" (List.ofFn xi) τ ∧
        τ.inp = rest ∧ τ.vars "input.remaining" = rest.length ∧
        τ.vars "input.valid" = 1 ∧ τ.InpBounded B ∧
        τ.vars "fe.n" = n ∧ τ.vars "fe.m" = m)
      (2 * ((36 * M.size + 115) * n + 26)) := by
  intro σ hσ
  rcases hσ with ⟨hws, hwn, hwd, hxis, hxin, hxid,
    hinput, hremaining, hvalid, hbounded, hn, hm⟩
  have hfirst := LaxReadVectorFromRegister.readVectorFromRegister_spec
    B M "fe.w" "fe.n" w (encodeVector xi ++ rest)
    h2 hMB hM hnB
    (by simpa only [List.append_assoc] using hwordsB)
    (by
      intro z hz
      exact hwords z (by simpa only [List.append_assoc] using hz))
    (by decide) (by decide)
  obtain ⟨τ, hr₁, hW, hτinput, hτremaining,
      hτvalid, hτbounded, _, hnτ⟩ := hfirst σ
    ⟨hws, hwn, hwd,
      by simpa only [List.append_assoc] using hinput,
      by simpa only [List.append_assoc] using hremaining,
      hvalid, hbounded, hn⟩
  have hmτ : τ.vars "fe.m" = m :=
    (hr₁.frame_var "fe.m" (by decide)).trans hm
  have hxisτ : (τ.arrs "fe.xi.s").length = n := by
    rw [hr₁.frame_arr "fe.xi.s" (by decide)]
    exact hxis
  have hxinτ : (τ.arrs "fe.xi.n").length = n := by
    rw [hr₁.frame_arr "fe.xi.n" (by decide)]
    exact hxin
  have hxidτ : (τ.arrs "fe.xi.d").length = n := by
    rw [hr₁.frame_arr "fe.xi.d" (by decide)]
    exact hxid
  have htailB : (encodeVector xi ++ rest).length < B := by
    simp only [List.length_append] at hwordsB ⊢
    omega
  have htailWords : ∀ z ∈ encodeVector xi ++ rest, z ≤ M := by
    intro z hz
    have hz' : z ∈ encodeVector w ++ encodeVector xi ++ rest := by
      simp only [List.mem_append] at hz ⊢
      tauto
    exact hwords z hz'
  have hsecond := LaxReadVectorFromRegister.readVectorFromRegister_spec
    B M "fe.xi" "fe.n" xi rest h2 hMB hM hnB
    htailB htailWords (by decide) (by decide)
  obtain ⟨υ, hr₂, hXi, hυinput, hυremaining,
      hυvalid, hυbounded, _, hnυ⟩ := hsecond τ
    ⟨hxisτ, hxinτ, hxidτ, hτinput,
      hτremaining, hτvalid, hτbounded, hnτ⟩
  have hWυ : Represents "fe.w" (List.ofFn w) υ :=
    represents_frame "fe.w" (List.ofFn w) hW hr₂ (by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> decide)
  have hmυ : υ.vars "fe.m" = m :=
    (hr₂.frame_var "fe.m" (by decide)).trans hmτ
  refine ⟨υ, ?_, hWυ, hXi, hυinput,
    hυremaining, hυvalid, hυbounded, hnυ, hmυ⟩
  simpa only [readWXi] using (hr₁.seq hr₂).mono (K' := 2 * ((36 * M.size + 115) * n + 26)) (by omega)

end FairDivision.FE.SpernerQPPaddedKKTReadWXiRAM
