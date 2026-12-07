import ArithmeticPrograms.Machines.LaxFiniteSubstitution
import Lax218471Proofs.PointwiseCompiler

/-!
# Actual finite machines with pointwise quantitative time bounds

This reuses the existing structured compiler and its per-library argument
bounds. A time ruler may depend separately on dimensions and binary input
length. It need not first be converted to one polynomial in the length of
an expanded persistent queue. Finite working alphabets remain attached.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace FairDivision.Optimization.FinitePointwiseRuntime

open Turing Lax218471.Subroutine Lax218471.Programs Lax218471.PolynomialTime
open Lax218471.Substitution FairDivision.Optimization.FiniteTM2
open Lax218471Proofs

structure Computer {α β A B : Type} (ea : α → List A) (eb : β → List B)
    (f : α → β) (bound : α → ℕ) extends TM2ComputableAux A B where
  workingAlphabetFinite : ∀ k, Fintype (toTM2ComputableAux.tm.Γ k)
  outputsFun : ∀ a, TM2OutputsInTime toTM2ComputableAux.tm
    ((ea a).map toTM2ComputableAux.inputAlphabet.symm)
    (some ((eb (f a)).map toTM2ComputableAux.outputAlphabet.symm)) (bound a)

variable {α β A B : Type} {ea : α → List A} {eb : β → List B}
  {f : α → β} {bound bound' : α → ℕ}

/-- Changing a certified time ruler preserves the literal machine and all
of its private alphabets. -/
def Computer.weaken (computer : Computer ea eb f bound)
    (h : ∀ a, bound a ≤ bound' a) : Computer ea eb f bound' where
  toTM2ComputableAux := computer.toTM2ComputableAux
  workingAlphabetFinite := computer.workingAlphabetFinite
  outputsFun a := {computer.outputsFun a with
    steps_le_m := (computer.outputsFun a).steps_le_m.trans (h a)}

/-- A usual finite polynomial computer already gives a quantitative
computer at its actual chosen polynomial, without changing that choice. -/
def ofFiniteComputer (computer : FiniteComputer ea eb f) :
    Computer ea eb f (fun a => computer.time.eval (ea a).length) where
  toTM2ComputableAux := computer.toTM2ComputableInPolyTime.toTM2ComputableAux
  workingAlphabetFinite := computer.workingAlphabetFinite
  outputsFun := computer.outputsFun

/-- Forget the stronger input-dependent ruler only when a reader wants the
usual fixed-agent polynomial interface. -/
def Computer.toFiniteComputer (computer : Computer ea eb f bound)
    (P : Polynomial ℕ) (hP : ∀ a, bound a ≤ P.eval (ea a).length) :
    FiniteComputer ea eb f where
  toTM2ComputableAux := computer.toTM2ComputableAux
  workingAlphabetFinite := computer.workingAlphabetFinite
  time := P
  outputsFun a := {computer.outputsFun a with
    steps_le_m := (computer.outputsFun a).steps_le_m.trans (hP a)}

section Structured

variable {K σ I : Type} [DecidableEq K] [Fintype A] [Inhabited A]
  [Fintype K] [Fintype σ] {R : I → List A → List A → Prop}

def syntaxWeight : Program K A σ I → ℕ
  | .atom _ | .call _ _ => 1
  | .seq p q => syntaxWeight p + syntaxWeight q
  | .branch _ p q => syntaxWeight p + syntaxWeight q + 1
  | .loop _ p => syntaxWeight p + 1

theorem syntaxWeight_positive (p : Program K A σ I) : 0 < syntaxWeight p := by
  induction p <;> simp_all [syntaxWeight] <;> omega

/-- The compiler overhead is a fixed syntactic sum of subroutine costs.
Its degree is never multiplied by a loop's number of iterations. -/
theorem overhead_le (library : ∀ i, FiniteImplementation (R i))
    (p : Program K A σ I) (size : I → ℕ) (C : ℕ) (hC : 1 ≤ C)
    (hLibrary : ∀ i, (library i).time.eval (size i) + 4 * size i + 4 ≤ C) :
    PointwiseCompiler.overhead (fun i => (library i).toImplementation) size p ≤
      syntaxWeight p * C := by
  induction p with
  | atom o => simp [PointwiseCompiler.overhead, syntaxWeight]; exact hC
  | call i port => simpa [PointwiseCompiler.overhead, syntaxWeight] using hLibrary i
  | seq p q hp hq =>
      simp only [PointwiseCompiler.overhead, syntaxWeight]
      nlinarith
  | branch b p q hp hq =>
      simp only [PointwiseCompiler.overhead, syntaxWeight]
      nlinarith
  | loop b p hp =>
      simp only [PointwiseCompiler.overhead, syntaxWeight]
      nlinarith

/-- The same actual compiler as `LaxFiniteSubstitution`, with a possibly
input-dependent size bound for each library entry. No new simulation. -/
noncomputable def compile
    (library : ∀ i, FiniteImplementation (R i)) (p : Program K A σ I)
    (input output : K) (initial : σ) (encoding : α → List A)
    (resultEncoding : β → List A) (function : α → β)
    (sizes : α → I → ℕ) (sourceSteps : α → ℕ)
    (hRun : ∀ a, PointwiseCompiler.Executes R (sizes a) p
      (ioStore input initial (encoding a))
      (ioStore output initial (resultEncoding (function a))) (sourceSteps a)) :
    Computer encoding resultEncoding function
      (fun a => sourceSteps a *
        PointwiseCompiler.overhead (fun i => (library i).toImplementation) (sizes a) p) := by
  let ordinary := fun i => (library i).toImplementation
  let routine := Compiler.routine ordinary p
  refine {
    tm := RoutineMachine.machine routine input output initial
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    workingAlphabetFinite := ?_
    outputsFun := ?_ }
  · intro k
    change Fintype (Sum.elim (fun _ : K => A) routine.Δ k)
    cases k with
    | inl _ =>
        change Fintype A
        exact inferInstance
    | inr k => exact LaxFiniteSubstitution.routine_alphabets_finite library p k
  · intro a
    have h := PointwiseCompiler.outputs ordinary p input output initial
      (sizes a) (encoding a) (resultEncoding (function a)) (sourceSteps a) (hRun a)
    change TM2OutputsInTime
      (RoutineMachine.machine routine input output initial)
      ((encoding a).map id) (some ((resultEncoding (function a)).map id))
      (sourceSteps a * PointwiseCompiler.overhead ordinary (sizes a) p)
    rw [List.map_id, List.map_id]
    exact Classical.choice h

/-- A fully explicit numerical ruler for this actual machine. Applications
supply the concrete source trace and actual library input bounds; no generic
polynomial-degree inference is used in this quantitative conclusion. -/
noncomputable def compileBounded
    (library : ∀ i, FiniteImplementation (R i)) (p : Program K A σ I)
    (input output : K) (initial : σ) (encoding : α → List A)
    (resultEncoding : β → List A) (function : α → β)
    (sizes : α → I → ℕ) (sourceSteps libraryCost : α → ℕ)
    (hRun : ∀ a, PointwiseCompiler.Executes R (sizes a) p
      (ioStore input initial (encoding a))
      (ioStore output initial (resultEncoding (function a))) (sourceSteps a))
    (hPositive : ∀ a, 1 ≤ libraryCost a)
    (hLibrary : ∀ a i, (library i).time.eval (sizes a i) + 4 * sizes a i + 4 ≤ libraryCost a) :
    Computer encoding resultEncoding function
      (fun a => sourceSteps a * syntaxWeight p * libraryCost a) :=
  (compile library p input output initial encoding resultEncoding function sizes sourceSteps hRun).weaken
    (fun a => by
      have h := overhead_le library p (sizes a) (libraryCost a) (hPositive a) (hLibrary a)
      simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (sourceSteps a) h)

end Structured

end FairDivision.Optimization.FinitePointwiseRuntime
