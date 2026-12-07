import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRawValuationsRAM
import ArithmeticPrograms.LinearProgramming.LaxReadSingletonRawFrame

/-!
# FE rho read from any valid raw rational triple

The valuation array and header metadata survive the singleton reader.  This
is the first scalar stage of the total FE query payload parser.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTRawRhoRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open FairDivision.Optimization

def headerFields : List String := ["fe.n", "fe.m", "fe.D", "fe.C"]

theorem readRho_raw_valid_spec
    (B M : ℕ) (xs rest : List ℕ) (rho : ℚ)
    (valuations : List ℚ)
    (h2 : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hxB : xs.length < B) (hwords : ∀ z ∈ xs, z ≤ M)
    (hdecode : Lax109476Proofs.WordDecoding.readRational xs =
      some (rho, rest)) :
    Spec B
      (fun σ =>
        (σ.arrs "fe.rho.s").length = 1 ∧
        (σ.arrs "fe.rho.n").length = 1 ∧
        (σ.arrs "fe.rho.d").length = 1 ∧
        σ.inp = xs ∧ σ.vars "input.remaining" = xs.length ∧
        σ.vars "input.valid" = 1 ∧ σ.InpBounded B ∧
        Represents "fe.v" valuations σ)
      (LaxReadSingletonWithInit.readSingletonWithInit "fe.rho")
      (fun σ τ =>
        Represents "fe.rho" [rho] τ ∧
        Represents "fe.v" valuations τ ∧
        τ.inp = rest ∧
        τ.vars "input.remaining" = rest.length ∧
        τ.vars "input.valid" = 1 ∧ τ.InpBounded B ∧
        ∀ f ∈ headerFields, τ.vars f = σ.vars f)
      ((36 * M.size + 115) + 28) := by
  let priorName : Fin 1 → String := fun _ => "fe.v"
  let priorValue : Fin 1 → List ℚ := fun _ => valuations
  have hframe : "fe.one" ∉
      (Lax109476Proofs.RamReadArray.readArray "fe.rho").wvars := by
    decide
  have hfieldFrame : ∀ f ∈ headerFields,
      f ∉ (LaxReadSingletonWithInit.readSingletonWithInit "fe.rho").wvars := by
    intro f hf
    simp only [headerFields, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide
  have harrayFrame : ∀ j : Fin 1, ∀ s ∈ [".s", ".n", ".d"],
      priorName j ++ s ∉
        (LaxReadSingletonWithInit.readSingletonWithInit "fe.rho").warrs := by
    intro j s hs
    fin_cases j
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> decide
  have h := LaxReadSingletonRawFrame.readSingletonWithInit_valid_spec_frame
    (k := 1) B M "fe.rho" xs rest rho headerFields
    priorName priorValue h2 hMB hM hxB hwords hdecode
    hframe hfieldFrame harrayFrame
  apply h.conseq
  · intro σ hσ
    rcases hσ with ⟨hs, hn, hd, hin, hrem,
      hvalid, hbounded, hv⟩
    refine ⟨hs, hn, hd, hin, hrem, hvalid, hbounded, ?_⟩
    intro j
    fin_cases j
    exact hv
  · intro σ τ _ hτ
    rcases hτ with ⟨hrho, hin, hrem, hvalid,
      hbounded, hfields, hprior⟩
    refine ⟨hrho, ?_, hin, hrem, hvalid,
      hbounded, hfields⟩
    simpa using hprior 0
  · exact le_rfl

end FairDivision.FE.SpernerQPPaddedKKTRawRhoRAM
