import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRawRhoRAM
import ArithmeticPrograms.LinearProgramming.LaxReadSingletonRawFrame
import Lax109476Proofs.RamReadArray

/-!
# Two FE scalar fields from arbitrary valid rational triples

The proof carries the valuation array and header fields through rho and M₀.
The pure raw decoder fixes the intermediate suffix, so the second reader's
word and length bounds follow from the first input tape.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTRawRhoM0RAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamReadBody
open FairDivision.Optimization
open SpernerQPPaddedKKTRawRhoRAM

def readRhoM0 : Com :=
  .seq (LaxReadSingletonWithInit.readSingletonWithInit "fe.rho")
    (LaxReadSingletonWithInit.readSingletonWithInit "fe.M0")

theorem readRhoM0_raw_valid_spec
    (B M : ℕ) (xs middle rest : List ℕ) (rho M₀ : ℚ)
    (valuations : List ℚ)
    (h2 : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hxB : xs.length < B) (hwords : ∀ z ∈ xs, z ≤ M)
    (hRho : Lax109476Proofs.WordDecoding.readRational xs =
      some (rho, middle))
    (hM0 : Lax109476Proofs.WordDecoding.readRational middle =
      some (M₀, rest)) :
    Spec B
      (fun σ =>
        (σ.arrs "fe.rho.s").length = 1 ∧
        (σ.arrs "fe.rho.n").length = 1 ∧
        (σ.arrs "fe.rho.d").length = 1 ∧
        (σ.arrs "fe.M0.s").length = 1 ∧
        (σ.arrs "fe.M0.n").length = 1 ∧
        (σ.arrs "fe.M0.d").length = 1 ∧
        σ.inp = xs ∧ σ.vars "input.remaining" = xs.length ∧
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
        ∀ f ∈ headerFields, τ.vars f = σ.vars f)
      (2 * ((36 * M.size + 115) + 28)) := by
  intro σ hσ
  rcases hσ with ⟨hρs, hρn, hρd, hM₀s, hM₀n,
    hM₀d, hinput, hremaining, hvalid, hbounded, hV⟩
  obtain ⟨τ, hr₁, hρ, hVτ, hinτ, hremτ,
      hvalidτ, hboundedτ, hfieldsτ⟩ :=
    (readRho_raw_valid_spec B M xs middle rho
      valuations h2 hMB hM hxB hwords hRho)
      σ ⟨hρs, hρn, hρd, hinput, hremaining,
        hvalid, hbounded, hV⟩
  have hM₀sτ : (τ.arrs "fe.M0.s").length = 1 := by
    rw [hr₁.frame_arr "fe.M0.s" (by decide)]
    exact hM₀s
  have hM₀nτ : (τ.arrs "fe.M0.n").length = 1 := by
    rw [hr₁.frame_arr "fe.M0.n" (by decide)]
    exact hM₀n
  have hM₀dτ : (τ.arrs "fe.M0.d").length = 1 := by
    rw [hr₁.frame_arr "fe.M0.d" (by decide)]
    exact hM₀d
  have hmiddle : middle = xs.drop 3 :=
    (Lax109476Proofs.RamReadArray.rational_drop
      xs rho middle hRho).symm
  have hmiddleB : middle.length < B := by
    rw [hmiddle]
    simp only [List.length_drop]
    omega
  have hmiddleWords : ∀ z ∈ middle, z ≤ M := by
    intro z hz
    rw [hmiddle] at hz
    exact hwords z (List.mem_of_mem_drop hz)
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
  obtain ⟨υ, hr₂, hM₀υ, hinυ, hremυ,
      hvalidυ, hboundedυ, hfieldsυ, hρυ⟩ :=
    (LaxReadSingletonRawFrame.readSingletonWithInit_valid_spec_frame
      (k := 1) B M "fe.M0" middle rest M₀ headerFields
      (fun _ : Fin 1 => "fe.rho") (fun _ : Fin 1 => [rho])
      h2 hMB hM hmiddleB hmiddleWords hM0
      hcountFrame hfieldFrame harrayFrame)
      τ ⟨hM₀sτ, hM₀nτ, hM₀dτ, hinτ, hremτ,
        hvalidτ, hboundedτ, by intro j; fin_cases j; exact hρ⟩
  have hVυ : Represents "fe.v" valuations υ :=
    represents_frame "fe.v" valuations hVτ hr₂ (by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> decide)
  refine ⟨υ, ?_, ?_, hM₀υ, hVυ, hinυ,
    hremυ, hvalidυ, hboundedυ, ?_⟩
  · simpa only [readRhoM0] using
      (hr₁.seq hr₂).mono
        (K' := 2 * ((36 * M.size + 115) + 28)) (by omega)
  · simpa using hρυ 0
  · intro f hf
    exact (hfieldsυ f hf).trans (hfieldsτ f hf)

end FairDivision.FE.SpernerQPPaddedKKTRawRhoM0RAM
