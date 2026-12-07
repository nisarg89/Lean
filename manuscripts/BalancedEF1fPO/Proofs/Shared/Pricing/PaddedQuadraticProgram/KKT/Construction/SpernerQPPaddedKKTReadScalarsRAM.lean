import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Construction.SpernerQPPaddedKKTReadRhoM0RAM
import ArithmeticPrograms.LinearProgramming.LaxReadSingletonWithInit

/-!
# Costed FE query scalar block

All three manuscript scalars are read as one-element reduced rational arrays.
The valuation matrix and header registers are preserved for the detected-mask
and padded-KKT LP entry builders.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTReadScalarsRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476.RationalEncoding
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamReadBody
open FairDivision.Optimization
open FairDivision.FE.SpernerQPPaddedKKTReadRhoRAM
open FairDivision.FE.SpernerQPPaddedKKTReadRhoM0RAM

def readScalars : Com :=
  .seq readRhoM0
    (LaxReadSingletonWithInit.readSingletonWithInit "fe.lam")

theorem readScalars_spec (B M : ℕ) (rho M₀ lam : ℚ)
    (rest : List ℕ) (valuations : List ℚ)
    (h2 : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hwordsB :
      (encodeRational rho ++ encodeRational M₀ ++
        encodeRational lam ++ rest).length < B)
    (hwords : ∀ z ∈
      encodeRational rho ++ encodeRational M₀ ++
        encodeRational lam ++ rest, z ≤ M) :
    Spec B
      (fun σ =>
        (σ.arrs "fe.rho.s").length = 1 ∧
        (σ.arrs "fe.rho.n").length = 1 ∧
        (σ.arrs "fe.rho.d").length = 1 ∧
        (σ.arrs "fe.M0.s").length = 1 ∧
        (σ.arrs "fe.M0.n").length = 1 ∧
        (σ.arrs "fe.M0.d").length = 1 ∧
        (σ.arrs "fe.lam.s").length = 1 ∧
        (σ.arrs "fe.lam.n").length = 1 ∧
        (σ.arrs "fe.lam.d").length = 1 ∧
        σ.inp = encodeRational rho ++ encodeRational M₀ ++
          encodeRational lam ++ rest ∧
        σ.vars "input.remaining" =
          (encodeRational rho ++ encodeRational M₀ ++
            encodeRational lam ++ rest).length ∧
        σ.vars "input.valid" = 1 ∧ σ.InpBounded B ∧
        Represents "fe.v" valuations σ)
      readScalars
      (fun σ τ =>
        Represents "fe.rho" [rho] τ ∧
        Represents "fe.M0" [M₀] τ ∧
        Represents "fe.lam" [lam] τ ∧
        Represents "fe.v" valuations τ ∧
        τ.inp = rest ∧
        τ.vars "input.remaining" = rest.length ∧
        τ.vars "input.valid" = 1 ∧ τ.InpBounded B ∧
        (∀ f ∈ headerFields, τ.vars f = σ.vars f))
      (3 * ((36 * M.size + 115) + 28)) := by
  intro σ hσ
  rcases hσ with ⟨hρs, hρn, hρd, hM₀s, hM₀n, hM₀d,
    hlams, hlamn, hlamd, hinput, hremaining,
    hvalid₀, hbounded, hV⟩
  have hfirst := readRhoM0_spec B M rho M₀
    (encodeRational lam ++ rest) valuations h2 hMB hM
    (by simpa only [List.append_assoc] using hwordsB)
    (by
      intro z hz
      exact hwords z (by simpa only [List.append_assoc] using hz))
  obtain ⟨τ, hr₁, hρ, hM₀, hVτ, hτinput,
      hτremaining, hτvalid, hτbounded, hτfields⟩ := hfirst σ
    ⟨hρs, hρn, hρd, hM₀s, hM₀n, hM₀d,
      by simpa only [List.append_assoc] using hinput,
      by simpa only [List.append_assoc] using hremaining,
      hvalid₀, hbounded, hV⟩
  have hlamsτ : (τ.arrs "fe.lam.s").length = 1 := by
    rw [hr₁.frame_arr "fe.lam.s" (by decide)]
    exact hlams
  have hlamnτ : (τ.arrs "fe.lam.n").length = 1 := by
    rw [hr₁.frame_arr "fe.lam.n" (by decide)]
    exact hlamn
  have hlamdτ : (τ.arrs "fe.lam.d").length = 1 := by
    rw [hr₁.frame_arr "fe.lam.d" (by decide)]
    exact hlamd
  have htailB : (encodeRational lam ++ rest).length < B := by
    simp only [List.length_append] at hwordsB ⊢
    omega
  have htailWords : ∀ z ∈ encodeRational lam ++ rest, z ≤ M := by
    intro z hz
    have hz' : z ∈ encodeRational rho ++ encodeRational M₀ ++
        encodeRational lam ++ rest := by
      simp only [List.mem_append] at hz ⊢
      tauto
    exact hwords z hz'
  let priorName : Fin 2 → String :=
    fun j => if j.val = 0 then "fe.rho" else "fe.M0"
  let priorValue : Fin 2 → List ℚ :=
    fun j => if j.val = 0 then [rho] else [M₀]
  have hcountFrame : "fe.one" ∉
      (Lax109476Proofs.RamReadArray.readArray "fe.lam").wvars := by
    decide
  have hfieldFrame : ∀ f ∈ headerFields,
      f ∉ (LaxReadSingletonWithInit.readSingletonWithInit "fe.lam").wvars := by
    intro f hf
    simp only [headerFields, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide
  have harrayFrame : ∀ j : Fin 2, ∀ s ∈ [".s", ".n", ".d"],
      priorName j ++ s ∉
        (LaxReadSingletonWithInit.readSingletonWithInit "fe.lam").warrs := by
    intro j s hs
    fin_cases j <;>
      (simp only [priorName, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢;
       rcases hs with rfl | rfl | rfl <;> decide)
  have hsecond := LaxReadSingletonWithInit.readSingletonWithInit_spec_frame
    (k := 2) B M "fe.lam" lam rest headerFields
    priorName priorValue h2 hMB hM htailB htailWords
    hcountFrame hfieldFrame harrayFrame
  obtain ⟨υ, hr₂, hlam, hυinput, hυremaining, hυvalid,
      hυbounded, _, _, hυfields, hprior⟩ := hsecond τ
    ⟨hlamsτ, hlamnτ, hlamdτ, hτinput, hτremaining,
      hτvalid, hτbounded, by
        intro j
        fin_cases j
        · simpa [priorName, priorValue] using hρ
        · simpa [priorName, priorValue] using hM₀⟩
  have hVυ : Represents "fe.v" valuations υ :=
    represents_frame "fe.v" valuations hVτ hr₂ (by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> decide)
  refine ⟨υ, ?_, ?_, ?_, hlam, hVυ, hυinput,
    hυremaining, hυvalid, hυbounded, ?_⟩
  · simpa only [readScalars] using
      (hr₁.seq hr₂).mono (by omega)
  · simpa [priorName, priorValue] using hprior 0
  · simpa [priorName, priorValue] using hprior 1
  · intro f hf
    exact (hυfields f hf).trans (hτfields f hf)

end FairDivision.FE.SpernerQPPaddedKKTReadScalarsRAM
