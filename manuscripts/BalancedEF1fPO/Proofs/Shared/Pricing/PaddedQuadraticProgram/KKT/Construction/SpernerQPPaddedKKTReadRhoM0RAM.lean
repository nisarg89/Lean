import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Construction.SpernerQPPaddedKKTReadRhoRAM
import ArithmeticPrograms.LinearProgramming.LaxReadSingletonWithInit

/-!
# Costed composition of the first two FE query scalars

This leaf carries the valuation array and header metadata through consecutive
rho and M₀ parses.  The same frame pattern applies to lam and the four vector
fields.
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTReadRhoM0RAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476.RationalEncoding
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamReadBody
open FairDivision.Optimization
open SpernerQPPaddedKKTReadRhoRAM

def readRhoM0 : Com :=
  .seq (LaxReadSingletonWithInit.readSingletonWithInit "fe.rho")
    (LaxReadSingletonWithInit.readSingletonWithInit "fe.M0")

theorem readRhoM0_spec (B M : ℕ) (rho M₀ : ℚ)
    (rest : List ℕ) (valuations : List ℚ)
    (h2 : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hwordsB :
      (encodeRational rho ++ encodeRational M₀ ++ rest).length < B)
    (hwords : ∀ z ∈
      encodeRational rho ++ encodeRational M₀ ++ rest, z ≤ M) :
    Spec B
      (fun σ =>
        (σ.arrs "fe.rho.s").length = 1 ∧
        (σ.arrs "fe.rho.n").length = 1 ∧
        (σ.arrs "fe.rho.d").length = 1 ∧
        (σ.arrs "fe.M0.s").length = 1 ∧
        (σ.arrs "fe.M0.n").length = 1 ∧
        (σ.arrs "fe.M0.d").length = 1 ∧
        σ.inp = encodeRational rho ++ encodeRational M₀ ++ rest ∧
        σ.vars "input.remaining" =
          (encodeRational rho ++ encodeRational M₀ ++ rest).length ∧
        σ.vars "input.valid" = 1 ∧ σ.InpBounded B ∧
        Represents "fe.v" valuations σ)
      readRhoM0
      (fun σ τ =>
        Represents "fe.rho" [rho] τ ∧
        Represents "fe.M0" [M₀] τ ∧
        Represents "fe.v" valuations τ ∧
        τ.inp = rest ∧
        τ.vars "input.remaining" = rest.length ∧
        τ.vars "input.valid" = 1 ∧ τ.InpBounded B ∧
        (∀ f ∈ headerFields, τ.vars f = σ.vars f))
      (2 * ((36 * M.size + 115) + 28)) := by
  intro σ hσ
  rcases hσ with ⟨hρs, hρn, hρd, hM₀s, hM₀n, hM₀d,
    hinput, hremaining, hvalid₀, hbounded, hV⟩
  have hfirst := readRho_spec B M rho (encodeRational M₀ ++ rest)
    valuations h2 hMB hM (by simpa only [List.append_assoc] using hwordsB)
    (by intro z hz; exact hwords z (by simpa only [List.append_assoc] using hz))
  obtain ⟨τ, hr₁, hρ, hVτ, hτinput, hτremaining,
      hτvalid, hτbounded, hτfields⟩ := hfirst σ
    ⟨hρs, hρn, hρd,
      by simpa only [List.append_assoc] using hinput,
      by simpa only [List.append_assoc] using hremaining,
      hvalid₀, hbounded, hV⟩
  have hM₀sτ : (τ.arrs "fe.M0.s").length = 1 := by
    rw [hr₁.frame_arr "fe.M0.s" (by decide)]
    exact hM₀s
  have hM₀nτ : (τ.arrs "fe.M0.n").length = 1 := by
    rw [hr₁.frame_arr "fe.M0.n" (by decide)]
    exact hM₀n
  have hM₀dτ : (τ.arrs "fe.M0.d").length = 1 := by
    rw [hr₁.frame_arr "fe.M0.d" (by decide)]
    exact hM₀d
  have htailB : (encodeRational M₀ ++ rest).length < B := by
    simp only [List.length_append] at hwordsB ⊢
    omega
  have htailWords : ∀ z ∈ encodeRational M₀ ++ rest, z ≤ M := by
    intro z hz
    have hz' : z ∈ encodeRational rho ++ encodeRational M₀ ++ rest := by
      simp only [List.mem_append] at hz ⊢
      tauto
    exact hwords z hz' 
  have hcountFrame : "fe.one" ∉
      (Lax109476Proofs.RamReadArray.readArray "fe.M0").wvars := by
    decide
  have hfieldFrame : ∀ f ∈ headerFields,
      f ∉ (LaxReadSingletonWithInit.readSingletonWithInit "fe.M0").wvars := by
    intro f hf
    simp only [headerFields, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide
  have harrayFrame : ∀ j : Fin 1, ∀ s ∈ [".s", ".n", ".d"],
      (fun _ : Fin 1 => "fe.rho") j ++ s ∉
        (LaxReadSingletonWithInit.readSingletonWithInit "fe.M0").warrs := by
    intro j s hs
    fin_cases j
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> decide
  have hsecond := LaxReadSingletonWithInit.readSingletonWithInit_spec_frame
    (k := 1) B M "fe.M0" M₀ rest headerFields
    (fun _ : Fin 1 => "fe.rho") (fun _ : Fin 1 => [rho])
    h2 hMB hM htailB htailWords hcountFrame hfieldFrame harrayFrame
  obtain ⟨υ, hr₂, hM₀, hυinput, hυremaining, hυvalid,
      hυbounded, _, _, hυfields, hρυ⟩ := hsecond τ
    ⟨hM₀sτ, hM₀nτ, hM₀dτ, hτinput, hτremaining,
      hτvalid, hτbounded, by intro j; fin_cases j; exact hρ⟩
  have hVυ : Represents "fe.v" valuations υ :=
    represents_frame "fe.v" valuations hVτ hr₂ (by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> decide)
  refine ⟨υ, ?_, ?_, hM₀, hVυ, hυinput,
    hυremaining, hυvalid, hυbounded, ?_⟩
  · simpa only [readRhoM0] using
      (hr₁.seq hr₂).mono (by omega)
  · simpa using hρυ 0
  · intro f hf
    exact (hυfields f hf).trans (hτfields f hf)

end FairDivision.FE.SpernerQPPaddedKKTReadRhoM0RAM
