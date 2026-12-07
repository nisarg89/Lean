import ArithmeticPrograms.Machines.FinitePointwiseRuntime
import ArithmeticPrograms.Machines.TM2HeterogeneousComposition

/-!
# Composition at the actual per-input runtime

The same disjoint-stack composition machine is used for both interfaces.
Its cost is the first execution plus two literal middle-tape copies plus
the second execution. The second call receives its own actual input bound.
No univariate polynomial at a global maximum stack size is substituted.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace FairDivision.Optimization.FinitePointwiseRuntime

open Turing Lax218471.PolynomialTime
open TM2HeterogeneousComposition

variable {α β γ A B C : Type} [Fintype B] [Inhabited B]
variable {ea : α → List A} {eb : β → List B} {ec : γ → List C}
variable {f : α → β} {g : β → γ} {t₁ : α → ℕ} {t₂ : β → ℕ}

/-- Exact source-specific time ruler for the actual finite composite. -/
noncomputable def compose (first : Computer ea eb f t₁) (second : Computer eb ec g t₂) :
    Computer ea ec (g ∘ f)
      (fun a => t₁ a+t₂ (f a)+2*(eb (f a)).length+2) where
  tm := TM2HeterogeneousComposition.machine first.toTM2ComputableAux second.toTM2ComputableAux
  inputAlphabet := first.inputAlphabet
  outputAlphabet := second.outputAlphabet
  workingAlphabetFinite := by
    intro k
    change Fintype (TM2HeterogeneousComposition.glyph
      first.toTM2ComputableAux second.toTM2ComputableAux k)
    cases k with
    | inl k => exact first.workingAlphabetFinite k
    | inr k =>
        cases k with
        | inl k => exact second.workingAlphabetFinite k
        | inr _ =>
            change Fintype B
            infer_instance
  outputsFun := by
    intro a
    apply Classical.choice
    obtain ⟨steps,hSteps,hRun⟩:=TM2HeterogeneousComposition.composed_run_exact
      first.toTM2ComputableAux second.toTM2ComputableAux a (t₁ a) (t₂ (f a))
      (first.outputsFun a) (second.outputsFun (f a))
    refine ⟨⟨⟨steps, ?_⟩,hSteps⟩⟩
    change (fun cfg => cfg.bind
      (TM2HeterogeneousComposition.machine first.toTM2ComputableAux
        second.toTM2ComputableAux).step)^[steps]
        (some (initList (TM2HeterogeneousComposition.machine
          first.toTM2ComputableAux second.toTM2ComputableAux)
          ((ea a).map first.inputAlphabet.invFun))) =
      some (haltList (TM2HeterogeneousComposition.machine
        first.toTM2ComputableAux second.toTM2ComputableAux)
        ((ec (g (f a))).map second.outputAlphabet.invFun))
    exact Lax218471Proofs.Runs.iterate hRun

/-- Reindex a pointwise computer without changing its literal machine or
its input-dependent clock. -/
def Computer.reindex {δ : Type} (computer : Computer ea eb f t₁) (h : δ → α) :
    Computer (fun d => ea (h d)) eb (f ∘ h) (fun d => t₁ (h d)) where
  toTM2ComputableAux := computer.toTM2ComputableAux
  workingAlphabetFinite := computer.workingAlphabetFinite
  outputsFun d := computer.outputsFun (h d)

/-- Change only the typed output interpretation when the emitted word is
literally equal, preserving both the machine and its quantitative bound. -/
def Computer.changeOutput {δ : Type} {ed : δ → List B} {k : α → δ}
    (computer : Computer ea eb f t₁) (h : ∀ a, eb (f a)=ed (k a)) :
    Computer ea ed k t₁ where
  toTM2ComputableAux := computer.toTM2ComputableAux
  workingAlphabetFinite := computer.workingAlphabetFinite
  outputsFun a := by simpa [←h a] using computer.outputsFun a

/-- Reuse the same code on an extensionally identical source word. -/
def Computer.changeInput {ed : α → List A}
    (computer : Computer ea eb f t₁) (h : ∀ a, ea a = ed a) :
    Computer ed eb f t₁ where
  toTM2ComputableAux := computer.toTM2ComputableAux
  workingAlphabetFinite := computer.workingAlphabetFinite
  outputsFun a := by simpa only [←h a] using computer.outputsFun a

end FairDivision.Optimization.FinitePointwiseRuntime
