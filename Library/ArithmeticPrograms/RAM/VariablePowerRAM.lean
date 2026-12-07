import ArithmeticPrograms.LinearProgramming.MixedRulerTokensRAM

/-!
# Shared counted multiplication with a runtime exponent

The original two declarations move once from UniformMixedRulerTokensRAM,
retaining their namespace, command and 12*e+6 contract. The proof uses the
same checked multiplication invariant and Run frame lemmas as
MixedRulerTokensRAM.power_spec; no mixed/exponential ruler resources are
needed by callers computing an ordinary power such as 2^k.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformMixedRulerTokensRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MixedRulerTokensRAM (multiplyBody)

def powerVariable : Com :=
  .seq (.assign "fe.ruler.t" (.lit 0))
    (.while (.lt (.var "fe.ruler.t") (.var "fe.ruler.limit")) multiplyBody)

/-- The same actual multiplication loop as `MixedRulerTokensRAM.power`,
with its exponent supplied by the already computed runtime register. -/
theorem powerVariable_spec (B accumulator multiplier e : ℕ)
    (hB : 3 < B) (hExponent : e + 1 < B) (hMultiplier : multiplier < B)
    (hProducts : ∀ t ≤ e, accumulator * multiplier ^ t < B) :
    Spec B (fun σ => σ.vars "fe.ruler.W" = accumulator ∧
      σ.vars "fe.ruler.base" = multiplier ∧ σ.vars "fe.ruler.limit" = e)
      powerVariable
      (fun σ τ => τ.vars "fe.ruler.W" = accumulator * multiplier ^ e ∧
        τ.vars "fe.ruler.base" = multiplier ∧ τ.arrs = σ.arrs ∧ τ.out = σ.out ∧
        τ.vars "fe.ruler.L" = σ.vars "fe.ruler.L") (12 * e + 6) := by
  let I := fun σ : Env => σ.vars "fe.ruler.limit" = e ∧
    σ.vars "fe.ruler.base" = multiplier ∧ σ.vars "fe.ruler.t" ≤ e ∧
    σ.vars "fe.ruler.W" = accumulator * multiplier ^ σ.vars "fe.ruler.t"
  have hStep : Spec B (fun σ => I σ ∧ σ.vars "fe.ruler.t" < e) multiplyBody
      (fun σ τ => I τ ∧ τ.vars "fe.ruler.t" = σ.vars "fe.ruler.t" + 1) 8 := by
    intro σ ⟨hI, ht⟩
    dsimp only [I] at hI
    have hOld := hProducts (σ.vars "fe.ruler.t") (by omega)
    have hNew := hProducts (σ.vars "fe.ruler.t" + 1) (by omega)
    rw [pow_succ] at hNew
    run_vcg
    all_goals simp_all [multiplyBody, I, Bop.apply_mul, Bop.apply_add, pow_succ,
      Nat.mul_assoc, Env.setVar]
    all_goals omega
  have hLoop := Spec.forRangeZero "fe.ruler.t" "fe.ruler.limit" I e 8
    (by omega) (by intro σ h; exact h.2.2.1)
    (by intro σ h; exact h.1) hStep
  intro σ hσ
  obtain ⟨τ, hRun, hInv, hDone⟩ := hLoop σ (by simp [I, hσ])
  have hTrace : Run B powerVariable σ τ (12 * e + 6) := by
    simpa only [powerVariable] using hRun
  refine ⟨τ, hTrace, ?_, hInv.2.1,
    hTrace.frame_arrs_eqOn (by simp [powerVariable, multiplyBody, Com.warrs]),
    hTrace.out_eq (by simp [powerVariable, multiplyBody, Com.NoWrite]),
    hTrace.frame_var _ (by simp [powerVariable, multiplyBody, Com.wvars])⟩
  simpa only [hDone] using hInv.2.2.2

end FairDivision.Optimization.UniformMixedRulerTokensRAM
