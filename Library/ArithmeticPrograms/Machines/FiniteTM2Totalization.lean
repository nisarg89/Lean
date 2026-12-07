import ArithmeticPrograms.Machines.PolynomialClockTM2
import ArithmeticPrograms.Machines.TM2HeterogeneousComposition

/-!
# Total polynomial extensions of typed finite TM2 computations

A typed runtime certificate only promises behavior on its typed input words.
It need not decide their validity or halt elsewhere. Generate a polynomial
unary clock on every input and then run the guarded source wrapper. The
result is an actual total polynomial-time word function which agrees with
every intended typed input. No regularity or decidability hypothesis on the
typed domain is introduced.


-/

set_option autoImplicit false

namespace FairDivision.Optimization.FiniteTM2Totalization

open Turing
open FairDivision.Optimization.FiniteTM2

noncomputable section

variable {α β A B : Type} [Fintype A] [Fintype B]
  [Inhabited A] [Inhabited B]
  {ea : α → List A} {eb : β → List B} {f : α → β}

def total (computer : FiniteComputer ea eb f) : List A → List B :=
  ClockedTM2.result computer.toTM2ComputableAux ∘
    PolynomialClockTM2.result A computer.time

/-- The total extension runs both fixed machines, including the clock
producer, its handoff copies, every guarded transition, and cleanup. -/
theorem total_finitePolytime (computer : FiniteComputer ea eb f) :
    FinitePolytime (id : List A → List A) (id : List B → List B)
      (total computer) := by
  exact TM2HeterogeneousComposition.finite_comp
    (PolynomialClockTM2.finitePolytime A computer.time)
    (ClockedTM2.framed_finitePolytime computer.toTM2ComputableAux
      computer.workingAlphabetFinite)

/-- Agreement is required only on actual typed encodings. Malformed inputs
are nevertheless handled by the total clocked machine above. -/
theorem total_agreement (computer : FiniteComputer ea eb f) (a : α) :
    total computer (ea a) = eb (f a) := by
  exact ClockedTM2.finiteComputer_frame_agreement computer a

/-- Existential interface used by the manuscript algorithm endpoints. -/
theorem exists_total (h : FinitePolytime ea eb f) :
    ∃ run : List A → List B,
      FinitePolytime (id : List A → List A) (id : List B → List B) run ∧
      ∀ a, run (ea a) = eb (f a) := by
  obtain ⟨computer⟩ := h
  exact ⟨total computer, total_finitePolytime computer,
    total_agreement computer⟩

end

end FairDivision.Optimization.FiniteTM2Totalization
