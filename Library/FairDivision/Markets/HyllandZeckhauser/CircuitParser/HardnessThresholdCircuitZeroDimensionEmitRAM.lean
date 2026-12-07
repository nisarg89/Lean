import FairDivision.Markets.HyllandZeckhauser.CircuitGraph.HardnessThresholdCircuitDimensionPrefixEmitRAM
import Mathlib.Tactic

/-! The rejected source branch emits two zero dimensions and a zero guard.  -/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitZeroDimensionEmitRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def emitZeroDimensions : Com :=
  .seq (.write (.lit 0))
    (.seq (.write (.lit 0))
      (.write (.lit 0)))

theorem emitZeroDimensions_spec (B : ℕ)
    (hB : 0 < B) :
    Spec B (fun _ => True) emitZeroDimensions
      (fun σ τ => τ.out = σ.out ++ [0, 0, 0] ∧
        τ.inp = σ.inp) 6 := by
  intro σ _
  let υ := { σ with out := σ.out ++ [0] }
  have h₁ : Run B (.write (.lit 0)) σ υ 2 := by
    simpa [υ, Expr.size] using
      Run.write (evalB_lit hB)
  let θ := { υ with out := υ.out ++ [0] }
  have h₂ : Run B (.write (.lit 0)) υ θ 2 := by
    simpa [θ, Expr.size] using
      Run.write (evalB_lit hB)
  let τ := { θ with out := θ.out ++ [0] }
  have h₃ : Run B (.write (.lit 0)) θ τ 2 := by
    simpa [τ, Expr.size] using
      Run.write (evalB_lit hB)
  refine ⟨τ, ?_, ?_, rfl⟩
  · simpa [emitZeroDimensions] using
      h₁.seq (h₂.seq h₃)
  · simp [τ, θ, υ, List.append_assoc]

end CircuitZeroDimensionEmitRAM
end FairDivision.FE.Hardness
