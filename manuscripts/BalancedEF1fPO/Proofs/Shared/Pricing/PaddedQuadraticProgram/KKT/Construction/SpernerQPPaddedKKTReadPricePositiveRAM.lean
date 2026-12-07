import ArithmeticPrograms.LinearProgramming.LaxReadVectorFromRegister
import Lax109476Proofs.RamReadBody

/-!
# Costed FE approximate-price and positive-potential reads

The price vector has item dimension and the positive-potential vector has
agent dimension.  The fixed reader switches its count register accordingly
and preserves both query dimensions and the first represented vector.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTReadPricePositiveRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476.RationalEncoding
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamReadBody
open FairDivision.Optimization

def readPricePositive : Com :=
  .seq (LaxReadVectorFromRegister.readVectorFromRegister "fe.price" "fe.m")
    (LaxReadVectorFromRegister.readVectorFromRegister "fe.positiveXi" "fe.n")

theorem readPricePositive_spec {n m : ℕ}
    (B M : ℕ) (price : Fin m → ℚ)
    (positiveXi : Fin n → ℚ) (rest : List ℕ)
    (h2 : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hnB : n < B) (hmB : m < B)
    (hwordsB :
      (encodeVector price ++ encodeVector positiveXi ++ rest).length < B)
    (hwords : ∀ z ∈
      encodeVector price ++ encodeVector positiveXi ++ rest, z ≤ M) :
    Spec B
      (fun σ =>
        (σ.arrs "fe.price.s").length = m ∧
        (σ.arrs "fe.price.n").length = m ∧
        (σ.arrs "fe.price.d").length = m ∧
        (σ.arrs "fe.positiveXi.s").length = n ∧
        (σ.arrs "fe.positiveXi.n").length = n ∧
        (σ.arrs "fe.positiveXi.d").length = n ∧
        σ.inp = encodeVector price ++ encodeVector positiveXi ++ rest ∧
        σ.vars "input.remaining" =
          (encodeVector price ++ encodeVector positiveXi ++ rest).length ∧
        σ.vars "input.valid" = 1 ∧ σ.InpBounded B ∧
        σ.vars "fe.n" = n ∧ σ.vars "fe.m" = m)
      readPricePositive
      (fun _ τ =>
        Represents "fe.price" (List.ofFn price) τ ∧
        Represents "fe.positiveXi" (List.ofFn positiveXi) τ ∧
        τ.inp = rest ∧ τ.vars "input.remaining" = rest.length ∧
        τ.vars "input.valid" = 1 ∧ τ.InpBounded B ∧
        τ.vars "fe.n" = n ∧ τ.vars "fe.m" = m)
      ((36 * M.size + 115) * (m + n) + 52) := by
  intro σ hσ
  rcases hσ with ⟨hps, hpn, hpd, hxs, hxn, hxd,
    hinput, hremaining, hvalid, hbounded, hn, hm⟩
  have hfirst := LaxReadVectorFromRegister.readVectorFromRegister_spec
    B M "fe.price" "fe.m" price (encodeVector positiveXi ++ rest)
    h2 hMB hM hmB
    (by simpa only [List.append_assoc] using hwordsB)
    (by
      intro z hz
      exact hwords z (by simpa only [List.append_assoc] using hz))
    (by decide) (by decide)
  obtain ⟨τ, hr₁, hPrice, hτinput, hτremaining,
      hτvalid, hτbounded, _, hmτ⟩ := hfirst σ
    ⟨hps, hpn, hpd,
      by simpa only [List.append_assoc] using hinput,
      by simpa only [List.append_assoc] using hremaining,
      hvalid, hbounded, hm⟩
  have hnτ : τ.vars "fe.n" = n :=
    (hr₁.frame_var "fe.n" (by decide)).trans hn
  have hxsτ : (τ.arrs "fe.positiveXi.s").length = n := by
    rw [hr₁.frame_arr "fe.positiveXi.s" (by decide)]
    exact hxs
  have hxnτ : (τ.arrs "fe.positiveXi.n").length = n := by
    rw [hr₁.frame_arr "fe.positiveXi.n" (by decide)]
    exact hxn
  have hxdτ : (τ.arrs "fe.positiveXi.d").length = n := by
    rw [hr₁.frame_arr "fe.positiveXi.d" (by decide)]
    exact hxd
  have htailB : (encodeVector positiveXi ++ rest).length < B := by
    simp only [List.length_append] at hwordsB ⊢
    omega
  have htailWords : ∀ z ∈ encodeVector positiveXi ++ rest, z ≤ M := by
    intro z hz
    have hz' : z ∈ encodeVector price ++ encodeVector positiveXi ++ rest := by
      simp only [List.mem_append] at hz ⊢
      tauto
    exact hwords z hz'
  have hsecond := LaxReadVectorFromRegister.readVectorFromRegister_spec
    B M "fe.positiveXi" "fe.n" positiveXi rest
    h2 hMB hM hnB htailB htailWords (by decide) (by decide)
  obtain ⟨υ, hr₂, hPositive, hυinput, hυremaining,
      hυvalid, hυbounded, _, hnυ⟩ := hsecond τ
    ⟨hxsτ, hxnτ, hxdτ, hτinput,
      hτremaining, hτvalid, hτbounded, hnτ⟩
  have hPriceυ : Represents "fe.price" (List.ofFn price) υ :=
    represents_frame "fe.price" (List.ofFn price) hPrice hr₂ (by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> decide)
  have hmυ : υ.vars "fe.m" = m :=
    (hr₂.frame_var "fe.m" (by decide)).trans hmτ
  refine ⟨υ, ?_, hPriceυ, hPositive, hυinput,
    hυremaining, hυvalid, hυbounded, hnυ, hmυ⟩
  simpa only [readPricePositive] using
    (hr₁.seq hr₂).mono (K' := (36 * M.size + 115) * (m + n) + 52)
      (by simp only [Nat.mul_add]; omega)

end FairDivision.FE.SpernerQPPaddedKKTReadPricePositiveRAM
