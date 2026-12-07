import GameTheoryComplexity.Backend.SearchReduction

/-!
# Public totalization of promised search relations

A promise is part of the final search problem's interpretation. On that
promise the accepted answers are exactly the original answers; every other
input has the sole dummy answer `[]`. A promise-preserving reduction keeps
its actual instance map and answer decoder unchanged under this wrapper.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.PromiseTotalization

abbrev Word := List Bool

def totalize (valid : Word → Prop) (core : Word → Word → Prop)
    (input answer : Word) : Prop :=
  (valid input ∧ core input answer) ∨ (¬ valid input ∧ answer = [])

theorem on_valid {valid : Word → Prop} {core : Word → Word → Prop}
    {input answer : Word} (h : valid input) :
    totalize valid core input answer ↔ core input answer := by
  constructor
  · rintro (⟨_, hCore⟩ | ⟨hInvalid, _⟩)
    · exact hCore
    · exact False.elim (hInvalid h)
  · intro hCore
    exact Or.inl ⟨h, hCore⟩

theorem on_invalid {valid : Word → Prop} {core : Word → Word → Prop}
    {input answer : Word} (h : ¬ valid input) :
    totalize valid core input answer ↔ answer = [] := by
  constructor
  · rintro (⟨hValid, _⟩ | ⟨_, hAnswer⟩)
    · exact False.elim (h hValid)
    · exact hAnswer
  · intro hAnswer
    exact Or.inr ⟨h, hAnswer⟩

/-- Totality still requires an actual solution on every promised input. -/
theorem total_of_total_on_promise {valid : Word → Prop}
    {core : Word → Word → Prop}
    (h : ∀ input, valid input → ∃ answer, core input answer) :
    ∀ input, ∃ answer, totalize valid core input answer := by
  classical
  intro input
  by_cases hValid : valid input
  · obtain ⟨answer, hAnswer⟩ := h input hValid
    exact ⟨answer, Or.inl ⟨hValid, hAnswer⟩⟩
  · exact ⟨[], Or.inr ⟨hValid, rfl⟩⟩

end FairDivision.Optimization.PromiseTotalization

namespace GameTheory.Complexity.Backend.SearchReduction

open FairDivision.Optimization.PromiseTotalization

/-- Retain exactly the same instance map and decoder. The additional proof
ensures that the new dummy branch can never be used along the reduction. -/
def totalize {source core : Word → Word → Prop} {valid : Word → Prop}
    (r : SearchReduction source core)
    (hValid : ∀ input, valid (r.instanceMap input)) :
    SearchReduction source (FairDivision.Optimization.PromiseTotalization.totalize valid core) where
  instanceMap := r.instanceMap
  instanceMap_mem_FP := r.instanceMap_mem_FP
  decode := r.decode
  decode_mem_FPn := r.decode_mem_FPn
  sound := by
    intro input answer hAnswer
    exact r.sound input answer ((on_valid (hValid input)).mp hAnswer)

end GameTheory.Complexity.Backend.SearchReduction
