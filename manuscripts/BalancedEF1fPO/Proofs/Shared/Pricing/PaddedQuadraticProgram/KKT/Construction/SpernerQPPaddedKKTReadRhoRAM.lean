import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Construction.SpernerQPPaddedKKTReadValuationsRAM
import ArithmeticPrograms.LinearProgramming.LaxReadSingletonWithInit
import Lax808846Proofs.Tactic

/-!
# First scalar field after the FE valuation table

The rho reader consumes its canonical triple, preserves the valuation
matrix and the four header registers, and records rho in a singleton rational
array.  This is the first composition step of the whole-query payload proof.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTReadRhoRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476.RationalEncoding
open Lax109476Proofs.RamRationalArrays
open FairDivision.Optimization

def headerFields : List String := ["fe.n", "fe.m", "fe.D", "fe.C"]

theorem readRho_spec (B M : ℕ) (rho : ℚ) (rest : List ℕ)
    (valuations : List ℚ)
    (h2 : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hwordsB : (encodeRational rho ++ rest).length < B)
    (hwords : ∀ z ∈ encodeRational rho ++ rest, z ≤ M) :
    Spec B
      (fun σ =>
        (σ.arrs "fe.rho.s").length = 1 ∧
        (σ.arrs "fe.rho.n").length = 1 ∧
        (σ.arrs "fe.rho.d").length = 1 ∧
        σ.inp = encodeRational rho ++ rest ∧
        σ.vars "input.remaining" = (encodeRational rho ++ rest).length ∧
        σ.vars "input.valid" = 1 ∧ σ.InpBounded B ∧
        Represents "fe.v" valuations σ)
      (LaxReadSingletonWithInit.readSingletonWithInit "fe.rho")
      (fun σ τ =>
        Represents "fe.rho" [rho] τ ∧
        Represents "fe.v" valuations τ ∧
        τ.inp = rest ∧
        τ.vars "input.remaining" = rest.length ∧
        τ.vars "input.valid" = 1 ∧ τ.InpBounded B ∧
        (∀ f ∈ headerFields, τ.vars f = σ.vars f))
      ((36 * M.size + 115) + 28) := by
  have hcountFrame : "fe.one" ∉
      (Lax109476Proofs.RamReadArray.readArray "fe.rho").wvars := by
    decide
  have hfieldFrame : ∀ f ∈ headerFields,
      f ∉ (LaxReadSingletonWithInit.readSingletonWithInit "fe.rho").wvars := by
    intro f hf
    simp only [headerFields, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide
  have harrayFrame : ∀ j : Fin 1, ∀ s ∈ [".s", ".n", ".d"],
      (fun _ : Fin 1 => "fe.v") j ++ s ∉
        (LaxReadSingletonWithInit.readSingletonWithInit "fe.rho").warrs := by
    intro j s hs
    fin_cases j
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> decide
  have h := LaxReadSingletonWithInit.readSingletonWithInit_spec_frame
    (k := 1) B M "fe.rho" rho rest headerFields
    (fun _ : Fin 1 => "fe.v") (fun _ : Fin 1 => valuations)
    h2 hMB hM hwordsB hwords hcountFrame hfieldFrame harrayFrame
  apply h.conseq
  · intro σ hσ
    rcases hσ with ⟨hs, hn, hd, hin, hrem, hvalid, hbounded, hv⟩
    refine ⟨hs, hn, hd, hin, hrem, hvalid, hbounded, ?_⟩
    intro j
    fin_cases j
    exact hv
  · intro σ τ _ hτ
    rcases hτ with ⟨hrho, hin, hrem, hvalid, hbounded,
      _, _, hfields, hprior⟩
    refine ⟨hrho, ?_, hin, hrem, hvalid, hbounded, hfields⟩
    simpa using hprior 0
  · exact le_rfl

end FairDivision.FE.SpernerQPPaddedKKTReadRhoRAM
