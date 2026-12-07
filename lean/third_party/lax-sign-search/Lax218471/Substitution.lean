import Lax218471.Programs

/-!
---
title: Polynomial-time substitution of black-box subroutines
type: theorem
---
A structured program with a fixed library of polynomial-time subroutines
compiles to an ordinary finite stack Turing machine. Every call includes
argument transfer, execution of the supplied machine, output transfer, and
cleanup of private storage. A bound on source instructions and on every
argument and reply yields a polynomial bound on actual machine execution.

The library is chosen before the input. Its implementations may be supplied
existentially by other theorems. Calls may be adaptive and may occur inside
loops, provided the execution proof supplies the stated uniform size bound.
-/

namespace Lax218471.Substitution

open Subroutine Programs PolynomialTime

/-- Compilation to a concrete subroutine, with polynomial overhead per source
instruction in the maximum call argument and reply length. -/
axiom compile {K A σ I : Type} [DecidableEq K] [Fintype A] [Inhabited A]
    (R : I → List A → List A → Prop)
    (library : ∀ i, Nonempty (Implementation (R i))) (p : Program K A σ I) :
    ∃ (r : Routine (fun _ : K => A) σ) (overhead : Polynomial ℕ),
      ∀ size s t n, Executes R size p s t n →
        ∃ m ≤ n * overhead.eval size, r.Executes s t m

/-- The caller's initial or final store, with a single designated data stack. -/
def ioStore {K A σ : Type} [DecidableEq K]
    (port : K) (initial : σ) (xs : List A) : Store (fun _ : K => A) σ :=
  ⟨initial, Function.update (fun _ => []) port xs⟩

/-- Polynomially many source instructions and polynomially bounded calls
suffice for polynomial-time computation by an actual finite TM2. -/
axiom polytime {K A σ I : Type} [DecidableEq K] [Fintype A] [Inhabited A]
    [Fintype K] [Fintype σ] {α β : Type}
    (R : I → List A → List A → Prop)
    (library : ∀ i, Nonempty (Implementation (R i))) (p : Program K A σ I)
    (input output : K) (initial : σ) (ea : α → List A) (eb : β → List A) (f : α → β)
    (steps size : Polynomial ℕ)
    (h : ∀ a, ∃ n ≤ steps.eval (ea a).length,
      Executes R (size.eval (ea a).length) p
        (ioStore input initial (ea a)) (ioStore output initial (eb (f a))) n) :
    Polytime ea eb f

end Lax218471.Substitution
