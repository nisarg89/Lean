import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRawRhoM0RAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Construction.SpernerQPPaddedKKTReadScalarsRAM
import ArithmeticPrograms.LinearProgramming.LaxReadSingletonRawFrame

/-!
# Three FE scalar fields from arbitrary valid rational triples

The scalar block reads rho, M₀, and lambda from the pure raw decoder's
successive suffixes.  It preserves the valuation table and all four header
registers for the remaining vector fields.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTRawScalarsRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamReadBody
open FairDivision.Optimization
open SpernerQPPaddedKKTRawRhoRAM
open SpernerQPPaddedKKTRawRhoM0RAM

theorem readScalars_raw_valid_spec
    (B M : ℕ) (xs afterRho afterM0 rest : List ℕ)
    (rho M₀ lam : ℚ) (valuations : List ℚ)
    (h2 : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hxB : xs.length < B) (hwords : ∀ z ∈ xs, z ≤ M)
    (hRho : Lax109476Proofs.WordDecoding.readRational xs =
      some (rho, afterRho))
    (hM0 : Lax109476Proofs.WordDecoding.readRational afterRho =
      some (M₀, afterM0))
    (hLam : Lax109476Proofs.WordDecoding.readRational afterM0 =
      some (lam, rest)) :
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
        σ.inp = xs ∧ σ.vars "input.remaining" = xs.length ∧
        σ.vars "input.valid" = 1 ∧ σ.InpBounded B ∧
        Represents "fe.v" valuations σ)
      SpernerQPPaddedKKTReadScalarsRAM.readScalars
      (fun σ τ =>
        Represents "fe.rho" [rho] τ ∧
        Represents "fe.M0" [M₀] τ ∧
        Represents "fe.lam" [lam] τ ∧
        Represents "fe.v" valuations τ ∧
        τ.inp = rest ∧
        τ.vars "input.remaining" = rest.length ∧
        τ.vars "input.valid" = 1 ∧ τ.InpBounded B ∧
        ∀ f ∈ headerFields, τ.vars f = σ.vars f)
      (3 * ((36 * M.size + 115) + 28)) := by
  intro σ hσ
  rcases hσ with ⟨hρs, hρn, hρd,
    hM₀s, hM₀n, hM₀d, hlams, hlamn, hlamd,
    hin, hrem, hvalid, hbound, hV⟩
  obtain ⟨τ, hr₁, hρ, hM₀, hVτ, hinτ,
      hremτ, hvalidτ, hboundτ, hfieldsτ⟩ :=
    (readRhoM0_raw_valid_spec B M xs afterRho afterM0
      rho M₀ valuations h2 hMB hM hxB hwords hRho hM0)
      σ ⟨hρs, hρn, hρd, hM₀s, hM₀n, hM₀d,
        hin, hrem, hvalid, hbound, hV⟩
  have hlamsτ : (τ.arrs "fe.lam.s").length = 1 := by
    rw [hr₁.frame_arr "fe.lam.s" (by decide)]
    exact hlams
  have hlamnτ : (τ.arrs "fe.lam.n").length = 1 := by
    rw [hr₁.frame_arr "fe.lam.n" (by decide)]
    exact hlamn
  have hlamdτ : (τ.arrs "fe.lam.d").length = 1 := by
    rw [hr₁.frame_arr "fe.lam.d" (by decide)]
    exact hlamd
  have hdropRho : afterRho = xs.drop 3 :=
    (Lax109476Proofs.RamReadArray.rational_drop
      xs rho afterRho hRho).symm
  have hdropM0 : afterM0 = afterRho.drop 3 :=
    (Lax109476Proofs.RamReadArray.rational_drop
      afterRho M₀ afterM0 hM0).symm
  have hafterM0B : afterM0.length < B := by
    rw [hdropM0, hdropRho]
    simp only [List.length_drop]
    omega
  have hafterM0Words : ∀ z ∈ afterM0, z ≤ M := by
    intro z hz
    rw [hdropM0, hdropRho] at hz
    exact hwords z
      (List.mem_of_mem_drop (List.mem_of_mem_drop hz))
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
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs <;>
      rcases hs with rfl | rfl | rfl <;> decide
  obtain ⟨υ, hr₂, hlamυ, hinυ, hremυ,
      hvalidυ, hboundυ, hfieldsυ, hpriorυ⟩ :=
    (LaxReadSingletonRawFrame.readSingletonWithInit_valid_spec_frame
      (k := 2) B M "fe.lam" afterM0 rest lam headerFields
      priorName priorValue h2 hMB hM hafterM0B
      hafterM0Words hLam hcountFrame hfieldFrame harrayFrame)
      τ ⟨hlamsτ, hlamnτ, hlamdτ, hinτ, hremτ,
        hvalidτ, hboundτ, by
          intro j
          fin_cases j
          · simpa [priorName, priorValue] using hρ
          · simpa [priorName, priorValue] using hM₀⟩
  have hVυ : Represents "fe.v" valuations υ :=
    represents_frame "fe.v" valuations hVτ hr₂ (by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> decide)
  refine ⟨υ, ?_, ?_, ?_, hlamυ, hVυ,
    hinυ, hremυ, hvalidυ, hboundυ, ?_⟩
  · simpa only [SpernerQPPaddedKKTReadScalarsRAM.readScalars,
      SpernerQPPaddedKKTRawRhoM0RAM.readRhoM0,
      SpernerQPPaddedKKTReadRhoM0RAM.readRhoM0] using
        ((hr₁.seq hr₂).mono
          (K' := 3 * ((36 * M.size + 115) + 28)) (by omega))
  · simpa [priorName, priorValue] using hpriorυ 0
  · simpa [priorName, priorValue] using hpriorυ 1
  · intro f hf
    exact (hfieldsυ f hf).trans (hfieldsτ f hf)

end FairDivision.FE.SpernerQPPaddedKKTRawScalarsRAM
