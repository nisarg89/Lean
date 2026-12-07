import Lax218471.PolynomialTime
import ArithmeticPrograms.Machines.FiniteTM2Polytime

/-!
# Transporting a fixed polynomial-time machine across typed domains

The proof fields in a typed input are not on the tape. Reindexing a
certified machine along a map of such inputs changes neither its code
nor its time polynomial. Likewise, an extensionally equal encoded
output may be assigned a different mathematical output type.


-/

set_option autoImplicit false

namespace FairDivision.Optimization.PolytimeDomainTransport

open Lax218471.PolynomialTime
open Turing
open FairDivision.Optimization.FiniteTM2

theorem reindex {α β δ A B : Type}
    {ea : α → List A} {eb : β → List B} {f : α → β}
    (h : Polytime ea eb f) (g : δ → α) :
    Polytime (ea ∘ g) eb (f ∘ g) := by
  obtain ⟨machine⟩ := h
  exact ⟨{
    toTM2ComputableAux := machine.toTM2ComputableAux
    time := machine.time
    outputsFun := fun d => machine.outputsFun (g d)
  }⟩

theorem changeOutput {α β γ A B : Type}
    {ea : α → List A} {eb : β → List B} {ec : γ → List B}
    {f : α → β} {g : α → γ}
    (h : Polytime ea eb f)
    (heq : ∀ a, eb (f a) = ec (g a)) :
    Polytime ea ec g := by
  obtain ⟨machine⟩ := h
  refine ⟨{
    toTM2ComputableAux := machine.toTM2ComputableAux
    time := machine.time
    outputsFun := ?_
  }⟩
  intro a
  rw [← heq a]
  exact machine.outputsFun a

/-- Reindexing keeps the same concrete machine and all of its alphabets. -/
theorem finiteReindex {α β δ A B : Type}
    {ea : α → List A} {eb : β → List B} {f : α → β}
    (h : FinitePolytime ea eb f) (g : δ → α) :
    FinitePolytime (ea ∘ g) eb (f ∘ g) := by
  obtain ⟨machine⟩ := h
  exact ⟨{
    toTM2ComputableAux := machine.toTM2ComputableAux
    time := machine.time
    outputsFun := fun d => machine.outputsFun (g d)
    workingAlphabetFinite := machine.workingAlphabetFinite
  }⟩

/-- Changing only the interpretation of an identical output word keeps the
same concrete machine and its finite private alphabets. -/
theorem finiteChangeOutput {α β γ A B : Type}
    {ea : α → List A} {eb : β → List B} {ec : γ → List B}
    {f : α → β} {g : α → γ}
    (h : FinitePolytime ea eb f)
    (heq : ∀ a, eb (f a) = ec (g a)) :
    FinitePolytime ea ec g := by
  obtain ⟨machine⟩ := h
  refine ⟨{
    toTM2ComputableAux := machine.toTM2ComputableAux
    time := machine.time
    outputsFun := ?_
    workingAlphabetFinite := machine.workingAlphabetFinite
  }⟩
  intro a
  rw [← heq a]
  exact machine.outputsFun a

/-- Reinterpret an extensionally identical source encoding without changing
its machine or clock. This is useful for erased invariant fields carried by
canonical persistent frames. -/
theorem finiteChangeInput {α β A B : Type}
    {ea ec : α → List A} {eb : β → List B} {f : α → β}
    (h : FinitePolytime ea eb f) (heq : ∀ a, ea a = ec a) :
    FinitePolytime ec eb f := by
  obtain ⟨machine⟩ := h
  refine ⟨{
    toTM2ComputableAux := machine.toTM2ComputableAux
    time := machine.time
    workingAlphabetFinite := machine.workingAlphabetFinite
    outputsFun := ?_ }⟩
  intro a
  simpa only [← heq a] using machine.outputsFun a

end FairDivision.Optimization.PolytimeDomainTransport
