import Lax218471.Substitution
import Lax218471Proofs.Compiler
import Lax218471Proofs.RoutineMachine

set_option backward.isDefEq.respectTransparency false

namespace Lax218471Proofs.Substitution

open Turing Lax218471.Subroutine Lax218471.Programs Lax218471.PolynomialTime
open Lax218471.Substitution Polynomial

/--
---
conclusion: Lax218471.Substitution.compile
---
-/
theorem compile {K A σ I : Type} [DecidableEq K] [Fintype A] [Inhabited A]
    (R : I → List A → List A → Prop)
    (library : ∀ i, Nonempty (Implementation (R i))) (p : Program K A σ I) :
    ∃ (r : Routine (fun _ : K => A) σ) (overhead : Polynomial ℕ),
      ∀ size s t n, Executes R size p s t n →
        ∃ m ≤ n * overhead.eval size, r.Executes s t m := by
  let lib := fun i => Classical.choice (library i)
  exact ⟨Compiler.routine lib p, Compiler.overhead lib p, fun _ _ _ _ h => Compiler.correct lib h⟩

/--
---
conclusion: Lax218471.Substitution.polytime
---
-/
theorem polytime {K A σ I : Type} [DecidableEq K] [Fintype A] [Inhabited A]
    [Fintype K] [Fintype σ] {α β : Type}
    (R : I → List A → List A → Prop)
    (library : ∀ i, Nonempty (Implementation (R i))) (p : Program K A σ I)
    (input output : K) (initial : σ) (ea : α → List A) (eb : β → List A) (f : α → β)
    (steps size : Polynomial ℕ)
    (h : ∀ a, ∃ n ≤ steps.eval (ea a).length,
      Executes R (size.eval (ea a).length) p
        (ioStore input initial (ea a)) (ioStore output initial (eb (f a))) n) :
    Polytime ea eb f := by
  obtain ⟨r, overhead, hc⟩ := compile R library p
  classical
  have hout : ∀ a, Nonempty (TM2OutputsInTime
      (RoutineMachine.machine r input output initial) (ea a) (some (eb (f a)))
      ((steps * overhead.comp size).eval (ea a).length)) := by
    intro a
    obtain ⟨n, hn, he⟩ := h a
    obtain ⟨m, hm, hr⟩ := hc _ _ _ _ he
    obtain ⟨htm⟩ := RoutineMachine.outputs r input output initial (ea a) (eb (f a)) m hr
    have hb : m ≤ (steps * overhead.comp size).eval (ea a).length := by
      simpa only [eval_mul, eval_comp] using
        hm.trans (Nat.mul_le_mul_right (overhead.eval (size.eval (ea a).length)) hn)
    exact ⟨{ htm with steps_le_m := htm.steps_le_m.trans hb }⟩
  refine ⟨{
    tm := RoutineMachine.machine r input output initial
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := steps * overhead.comp size
    outputsFun := ?_ }⟩
  intro a
  change TM2OutputsInTime (RoutineMachine.machine r input output initial)
    ((ea a).map id) (some ((eb (f a)).map id)) ((steps * overhead.comp size).eval (ea a).length)
  rw [List.map_id, List.map_id]
  exact Classical.choice (hout a)

end Lax218471Proofs.Substitution
