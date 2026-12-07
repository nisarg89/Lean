import Lax218471.PolynomialTime
import Lax218471Proofs.OutputBounds

/-!
# Polynomial TM2 computers with finite working alphabets

Mathlib's `FinTM2` records finite stack indices, labels, and control, but only
requires its input stack alphabet to be finite. The TM2-to-FP theorem also
needs finiteness of every private stack alphabet. Keep that witness attached
to the actual computer through RAM simulation and structured substitution.

This is a refinement of the existing `Polytime` API, with a forgetful theorem;
it does not add an assumption to any machine constructed by this project.

-/

set_option autoImplicit false

namespace FairDivision.Optimization.FiniteTM2

open Turing Lax218471.PolynomialTime

structure FiniteComputer {α β A B : Type}
    (ea : α → List A) (eb : β → List B) (f : α → β)
    extends TM2ComputableInPolyTime ea eb f where
  workingAlphabetFinite : ∀ k, Fintype (toTM2ComputableInPolyTime.tm.Γ k)

/-- An actual polynomial computer together with its private alphabet witnesses. -/
def FinitePolytime {α β A B : Type}
    (ea : α → List A) (eb : β → List B) (f : α → β) : Prop :=
  Nonempty (FiniteComputer ea eb f)

theorem FinitePolytime.toPolytime {α β A B : Type}
    {ea : α → List A} {eb : β → List B} {f : α → β}
    (h : FinitePolytime ea eb f) : Polytime ea eb f := by
  obtain ⟨computer⟩ := h
  exact ⟨computer.toTM2ComputableInPolyTime⟩

structure FiniteImplementation {A : Type} (R : List A → List A → Prop)
    extends Implementation R where
  workingAlphabetFinite : ∀ k, Fintype (toImplementation.tm.Γ k)

/-- The graph implementation uses exactly the given machine, hence keeps its
working alphabet witnesses without any conversion or simulation. -/
def FiniteComputer.graphImplementation {α β A : Type}
    {ea : α → List A} {eb : β → List A} {f : α → β}
    (computer : FiniteComputer ea eb f) :
    FiniteImplementation (Graph ea eb f) where
  toImplementation := Lax218471Proofs.OutputBounds.implementation
    computer.toTM2ComputableInPolyTime
  workingAlphabetFinite := computer.workingAlphabetFinite

theorem FinitePolytime.graph_realizable {α β A : Type}
    {ea : α → List A} {eb : β → List A} {f : α → β}
    (h : FinitePolytime ea eb f) :
    Nonempty (FiniteImplementation (Graph ea eb f)) := by
  obtain ⟨computer⟩ := h
  exact ⟨computer.graphImplementation⟩

end FairDivision.Optimization.FiniteTM2
