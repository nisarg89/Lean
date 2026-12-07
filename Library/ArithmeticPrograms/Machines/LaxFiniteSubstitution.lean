import ArithmeticPrograms.Machines.FiniteTM2Polytime
import Lax218471Proofs.Substitution
import Lax218471Proofs.Combinators

/-!
# Finite alphabet companion to structured TM2 substitution

This module reuses the existing compiler and its correctness proof. It adds
only the invariant omitted by the older existential interface: every private
stack alphabet of the chosen library and the resulting routine is finite.
No new machine simulation is introduced.


-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace FairDivision.Optimization.LaxFiniteSubstitution

open Turing Polynomial
open Lax218471.Subroutine Lax218471.Programs Lax218471.PolynomialTime
open Lax218471.Substitution Lax218471Proofs
open FairDivision.Optimization.FiniteTM2

/-- The actual structured compiler forms private alphabets only by retaining
one library alphabet or taking a finite disjoint union of existing ones. -/
noncomputable def routine_alphabets_finite
    {K A σ I : Type} [DecidableEq K] [Fintype A] [Inhabited A]
    {R : I → List A → List A → Prop}
    (library : ∀ i, FiniteImplementation (R i)) (p : Program K A σ I) :
    ∀ w, Fintype
      ((Compiler.routine (fun i => (library i).toImplementation) p).Δ w) := by
  induction p with
  | atom o =>
      change ∀ w : Empty, Fintype A
      intro w
      exact w.elim
  | call i port =>
      change ∀ w : Unit ⊕ (library i).tm.K,
        Fintype (Sum.elim (fun _ : Unit => A) (library i).tm.Γ w)
      intro w
      cases w with
      | inl _ =>
          change Fintype A
          exact inferInstance
      | inr k => exact (library i).workingAlphabetFinite k
  | seq p q hp hq =>
      change ∀ w :
          (Compiler.routine (fun i => (library i).toImplementation) p).W ⊕
          (Compiler.routine (fun i => (library i).toImplementation) q).W,
        Fintype (Sum.elim
          (Compiler.routine (fun i => (library i).toImplementation) p).Δ
          (Compiler.routine (fun i => (library i).toImplementation) q).Δ w)
      intro w
      cases w with
      | inl w => exact hp w
      | inr w => exact hq w
  | branch b p q hp hq =>
      change ∀ w :
          (Compiler.routine (fun i => (library i).toImplementation) p).W ⊕
          (Compiler.routine (fun i => (library i).toImplementation) q).W,
        Fintype (Sum.elim
          (Compiler.routine (fun i => (library i).toImplementation) p).Δ
          (Compiler.routine (fun i => (library i).toImplementation) q).Δ w)
      intro w
      cases w with
      | inl w => exact hp w
      | inr w => exact hq w
  | loop b p hp => exact hp

/-- The finite alphabet version of the existing substitution theorem uses
`Compiler.routine` directly so its alphabet witnesses remain available. -/
theorem polytime
    {K A σ I : Type} [DecidableEq K] [Fintype A] [Inhabited A]
    [Fintype K] [Fintype σ] {α β : Type}
    (R : I → List A → List A → Prop)
    (library : ∀ i, Nonempty (FiniteImplementation (R i)))
    (p : Program K A σ I)
    (input output : K) (initial : σ)
    (ea : α → List A) (eb : β → List A) (f : α → β)
    (steps size : Polynomial ℕ)
    (h : ∀ a, ∃ n ≤ steps.eval (ea a).length,
      Executes R (size.eval (ea a).length) p
        (ioStore input initial (ea a))
        (ioStore output initial (eb (f a))) n) :
    FinitePolytime ea eb f := by
  classical
  let lib := fun i => Classical.choice (library i)
  let ordinaryLib := fun i => (lib i).toImplementation
  let r := Compiler.routine ordinaryLib p
  let overhead := Compiler.overhead ordinaryLib p
  have hc : ∀ size s t n, Executes R size p s t n →
      ∃ m ≤ n * overhead.eval size, r.Executes s t m := by
    intro size s t n he
    exact Compiler.correct ordinaryLib he
  have hout : ∀ a, Nonempty (TM2OutputsInTime
      (RoutineMachine.machine r input output initial) (ea a)
      (some (eb (f a)))
      ((steps * overhead.comp size).eval (ea a).length)) := by
    intro a
    obtain ⟨n, hn, he⟩ := h a
    obtain ⟨m, hm, hr⟩ := hc _ _ _ _ he
    obtain ⟨htm⟩ := RoutineMachine.outputs r input output initial
      (ea a) (eb (f a)) m hr
    have hb : m ≤ (steps * overhead.comp size).eval (ea a).length := by
      simpa only [eval_mul, eval_comp] using
        hm.trans (Nat.mul_le_mul_right
          (overhead.eval (size.eval (ea a).length)) hn)
    exact ⟨{ htm with steps_le_m := htm.steps_le_m.trans hb }⟩
  refine ⟨{
    tm := RoutineMachine.machine r input output initial
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := steps * overhead.comp size
    outputsFun := ?_
    workingAlphabetFinite := ?_ }⟩
  · intro a
    change TM2OutputsInTime (RoutineMachine.machine r input output initial)
      ((ea a).map id) (some ((eb (f a)).map id))
      ((steps * overhead.comp size).eval (ea a).length)
    rw [List.map_id, List.map_id]
    exact Classical.choice (hout a)
  · intro k
    change Fintype (Sum.elim (fun _ : K => A) r.Δ k)
    cases k with
    | inl _ =>
        change Fintype A
        exact inferInstance
    | inr w => exact routine_alphabets_finite lib p w

/-- Composition through the same two-call structured program as the existing
`Combinators.comp`; both concrete library computers keep their alphabets. -/
theorem comp {α β γ A : Type} [Fintype A] [Inhabited A]
    {ea : α → List A} {eb : β → List A} {ec : γ → List A}
    {f : α → β} {g : β → γ}
    (hf : FinitePolytime ea eb f) (hg : FinitePolytime eb ec g) :
    FinitePolytime ea ec (g ∘ f) := by
  classical
  obtain ⟨sf, hsf⟩ := Combinators.output_size hf.toPolytime
  obtain ⟨sg, hsg⟩ := Combinators.output_size hg.toPolytime
  let R : Bool → List A → List A → Prop := fun b =>
    if b then Graph eb ec g else Graph ea eb f
  have library : ∀ b, Nonempty (FiniteImplementation (R b)) := by
    intro b
    cases b
    · exact hf.graph_realizable
    · exact hg.graph_realizable
  let p : Program Unit A Unit Bool := .seq (.call false ()) (.call true ())
  apply polytime R library p () () () ea ec (g ∘ f)
    (C 2) (X + sf + sg.comp sf)
  intro a
  have hmid := hsf a
  have hout := (hsg (f a)).trans (PolynomialBounds.eval_mono sg hmid)
  have hinput : (ea a).length ≤
      (X + sf + sg.comp sf).eval (ea a).length := by simp; omega
  have hmiddle : (eb (f a)).length ≤
      (X + sf + sg.comp sf).eval (ea a).length := by simp; omega
  have houtput : (ec (g (f a))).length ≤
      (X + sf + sg.comp sf).eval (ea a).length := by simp; omega
  have hfirst := Executes.call (R := R) (σ := Unit) false ()
    (ioStore () () (ea a)) (eb (f a))
    (by exact ⟨a, by simp [ioStore], rfl⟩)
    (by simpa [ioStore] using hinput) hmiddle
  rw [Combinators.store_replace] at hfirst
  have hsecond := Executes.call (R := R) (σ := Unit) true ()
    (ioStore () () (eb (f a))) (ec (g (f a)))
    (by exact ⟨f a, by simp [ioStore], rfl⟩)
    (by simpa [ioStore] using hmiddle) houtput
  rw [Combinators.store_replace] at hsecond
  exact ⟨2, by simp, Executes.seq hfirst hsecond⟩

end FairDivision.Optimization.LaxFiniteSubstitution

namespace FairDivision.Optimization.FiniteTM2

/-- Method form of finite alphabet composition. -/
theorem FinitePolytime.comp {α β γ A : Type} [Fintype A] [Inhabited A]
    {ea : α → List A} {eb : β → List A} {ec : γ → List A}
    {f : α → β} {g : β → γ}
    (hf : FinitePolytime ea eb f) (hg : FinitePolytime eb ec g) :
    FinitePolytime ea ec (g ∘ f) :=
  LaxFiniteSubstitution.comp hf hg

end FairDivision.Optimization.FiniteTM2
