import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerPersistentStackCopyTM2
import ArithmeticPrograms.LinearProgramming.Machines.LaxExactLPCallTM2
import Mathlib.Tactic

/-!
# Finite-state duplication of an exact LP caller's binary query

The exact LP subroutine replaces its input stack.  This fixed program
copies the caller's input from port 0 to port 1 in the **same order** and
retains the original on port 0. Port 2 is empty on return. Its finite
control stores only one binary alphabet symbol. The exact source cost is
`9 * input.length + 5`, independent of the contents of the query.

This is
-/

set_option autoImplicit false

namespace FairDivision.Optimization.LaxExactLPQueryDuplicateTM2

open Lax759944.BinaryWordEncoding
open Lax218471.Programs Lax218471.Subroutine
open FairDivision.FE.SpernerPersistentStackCopyTM2
open FairDivision.Optimization.LaxExactLPCallTM2

/- The copier contains no subroutine call, so its trace is independent
of the contract used by its surrounding program. -/
variable {R : Unit → List Symbol → List Symbol → Prop}

private def popSource : Op Port Symbol Control :=
  .pop 0 (fun state x => (state.1, x.getD .zero))
private def pushScratch : Op Port Symbol Control :=
  .push 2 (fun state => state.2)
private def peekSource : Op Port Symbol Control :=
  .peek 0 (fun state x => (x.isSome, state.2))

private def toScratchOne : Program Port Symbol Control Unit :=
  .seq (.atom popSource)
    (.seq (.atom pushScratch) (.atom peekSource))

private def toScratchOneOutput (s : CopyStore) : CopyStore :=
  peekSource.apply (pushScratch.apply (popSource.apply s))

private theorem toScratchOne_exec (size : ℕ) (s : CopyStore) :
    Executes R size toScratchOne s (toScratchOneOutput s) 3 := by
  let s₁ := popSource.apply s
  let s₂ := pushScratch.apply s₁
  let s₃ := peekSource.apply s₂
  have h₁ : Executes R size (.atom popSource) s s₁ 1 :=
    Executes.atom popSource s
  have h₂ : Executes R size (.atom pushScratch) s₁ s₂ 1 :=
    Executes.atom pushScratch s₁
  have h₃ : Executes R size (.atom peekSource) s₂ s₃ 1 :=
    Executes.atom peekSource s₂
  simpa [toScratchOne, toScratchOneOutput, s₁, s₂, s₃] using
    Executes.seq h₁ (Executes.seq h₂ h₃)

private theorem toScratchOneOutput_spec (bit saved : Symbol)
    (source reply scratch : List Symbol) (running : Bool) :
    toScratchOneOutput
      (store (bit :: source) reply scratch running saved) =
      store source reply (bit :: scratch) source.head?.isSome bit := by
  simp only [toScratchOneOutput,store,popSource,pushScratch,peekSource,Op.apply]
  congr 1
  funext k
  fin_cases k <;> simp

private def popScratch : Op Port Symbol Control :=
  .pop 2 (fun state x => (state.1, x.getD .zero))
private def pushSource : Op Port Symbol Control :=
  .push 0 (fun state => state.2)
private def pushSolver : Op Port Symbol Control :=
  .push 1 (fun state => state.2)
private def peekScratch : Op Port Symbol Control :=
  .peek 2 (fun state x => (x.isSome, state.2))

private def toBothOne : Program Port Symbol Control Unit :=
  .seq (.atom popScratch)
    (.seq (.atom pushSource)
      (.seq (.atom pushSolver) (.atom peekScratch)))

private def toBothOneOutput (s : CopyStore) : CopyStore :=
  peekScratch.apply (pushSolver.apply
    (pushSource.apply (popScratch.apply s)))

private theorem toBothOne_exec (size : ℕ) (s : CopyStore) :
    Executes R size toBothOne s (toBothOneOutput s) 4 := by
  let s₁ := popScratch.apply s
  let s₂ := pushSource.apply s₁
  let s₃ := pushSolver.apply s₂
  let s₄ := peekScratch.apply s₃
  have h₁ : Executes R size (.atom popScratch) s s₁ 1 :=
    Executes.atom popScratch s
  have h₂ : Executes R size (.atom pushSource) s₁ s₂ 1 :=
    Executes.atom pushSource s₁
  have h₃ : Executes R size (.atom pushSolver) s₂ s₃ 1 :=
    Executes.atom pushSolver s₂
  have h₄ : Executes R size (.atom peekScratch) s₃ s₄ 1 :=
    Executes.atom peekScratch s₃
  simpa [toBothOne, toBothOneOutput, s₁, s₂, s₃, s₄] using
    Executes.seq h₁ (Executes.seq h₂ (Executes.seq h₃ h₄))

private theorem toBothOneOutput_spec (bit saved : Symbol)
    (source reply scratch : List Symbol) (running : Bool) :
    toBothOneOutput
      (store source reply (bit :: scratch) running saved) =
      store (bit :: source) (bit :: reply) scratch
        scratch.head?.isSome bit := by
  simp only [toBothOneOutput,store,popScratch,pushSource,pushSolver,peekScratch,Op.apply]
  congr 1
  funext k
  fin_cases k <;> simp

private theorem toScratchCore (size : ℕ) (source reply scratch : List Symbol)
    (saved : Symbol) :
    ∃ saved', Executes R size
      (.loop (fun state : Control => state.1) toScratchOne)
      (store source reply scratch source.head?.isSome saved)
      (store [] reply (source.reverse ++ scratch) false saved')
      (4 * source.length + 1) := by
  induction source generalizing scratch saved with
  | nil =>
      refine ⟨saved, ?_⟩
      simpa using (Executes.loop_false (R := R) (size := size)
        (p := toScratchOne)
        (s := store [] reply scratch false saved) (by rfl))
  | cons bit rest ih =>
      let start := store (bit :: rest) reply scratch true saved
      have hstep : Executes R size toScratchOne start
          (store rest reply (bit :: scratch)
            rest.head?.isSome bit) 3 := by
        simpa only [start, toScratchOneOutput_spec] using
          toScratchOne_exec size start
      obtain ⟨saved', htail⟩ := ih (bit :: scratch) bit
      have hloop : Executes R size
          (.loop (fun state : Control => state.1) toScratchOne)
          start
          (store [] reply (rest.reverse ++ bit :: scratch)
            false saved')
          (3 + (4 * rest.length + 1) + 1) :=
        Executes.loop_true (by rfl) hstep htail
      refine ⟨saved', ?_⟩
      have hCost : 3+(4*rest.length+1)+1=4*(rest.length+1)+1 := by omega
      rw [hCost] at hloop
      simpa [start,List.reverse_cons,List.append_assoc] using hloop

private theorem toBothCore (size : ℕ) (scratch source reply : List Symbol)
    (saved : Symbol) :
    ∃ saved', Executes R size
      (.loop (fun state : Control => state.1) toBothOne)
      (store source reply scratch scratch.head?.isSome saved)
      (store (scratch.reverse ++ source)
        (scratch.reverse ++ reply) [] false saved')
      (5 * scratch.length + 1) := by
  induction scratch generalizing source reply saved with
  | nil =>
      refine ⟨saved, ?_⟩
      simpa using (Executes.loop_false (R := R) (size := size)
        (p := toBothOne)
        (s := store source reply [] false saved) (by rfl))
  | cons bit rest ih =>
      let start := store source reply (bit :: rest) true saved
      have hstep : Executes R size toBothOne start
          (store (bit :: source) (bit :: reply) rest
            rest.head?.isSome bit) 4 := by
        simpa only [start, toBothOneOutput_spec] using
          toBothOne_exec size start
      obtain ⟨saved', htail⟩ := ih (bit :: source) (bit :: reply) bit
      have hloop : Executes R size
          (.loop (fun state : Control => state.1) toBothOne)
          start
          (store (rest.reverse ++ bit :: source)
            (rest.reverse ++ bit :: reply) [] false saved')
          (4 + (5 * rest.length + 1) + 1) :=
        Executes.loop_true (by rfl) hstep htail
      refine ⟨saved', ?_⟩
      have hCost : 4+(5*rest.length+1)+1=5*(rest.length+1)+1 := by omega
      rw [hCost] at hloop
      simpa [start,List.reverse_cons,List.append_assoc] using hloop

private def reset : Op Port Symbol Control :=
  .load (fun _ => (false, Symbol.zero))

/-- The original query remains on port 0; an identical copy is on port 1. -/
def program : Program Port Symbol Control Unit :=
  .seq (.atom peekSource)
    (.seq (.loop (fun state => state.1) toScratchOne)
      (.seq (.atom peekScratch)
        (.seq (.loop (fun state => state.1) toBothOne)
          (.atom reset))))

theorem program_exec_prefix (size : ℕ)
    (input reply : List Symbol) :
    Executes R size program
      (store input reply [] false .zero)
      (store input (input ++ reply) [] false .zero)
      (9 * input.length + 5) := by
  have hpeek : Executes R size (.atom peekSource)
      (store input reply [] false .zero)
      (store input reply [] input.head?.isSome .zero) 1 := by
    have h : peekSource.apply (store input reply [] false .zero) =
        store input reply [] input.head?.isSome .zero := by
      rfl
    simpa only [h] using
      (Executes.atom (R := R) (size := size)
        peekSource (store input reply [] false .zero))
  obtain ⟨saved₁, hcopy⟩ := toScratchCore size input reply [] .zero
  simp only [List.append_nil] at hcopy
  have hpeekScratch : Executes R size (.atom peekScratch)
      (store [] reply input.reverse false saved₁)
      (store [] reply input.reverse
        input.reverse.head?.isSome saved₁) 1 := by
    have h : peekScratch.apply
        (store [] reply input.reverse false saved₁) =
        store [] reply input.reverse
          input.reverse.head?.isSome saved₁ := by
      rfl
    simpa only [h] using
      (Executes.atom (R := R) (size := size)
        peekScratch (store [] reply input.reverse false saved₁))
  obtain ⟨saved₂, hboth⟩ :=
    toBothCore size input.reverse [] reply saved₁
  have hboth' : Executes R size
      (.loop (fun state : Control => state.1) toBothOne)
      (store [] reply input.reverse
        input.reverse.head?.isSome saved₁)
      (store input (input ++ reply) [] false saved₂)
      (5 * input.reverse.length + 1) := by
    simpa [List.reverse_reverse] using hboth
  have hreset : Executes R size (.atom reset)
      (store input (input ++ reply) [] false saved₂)
      (store input (input ++ reply) [] false .zero) 1 := by
    have h : reset.apply
        (store input (input ++ reply) [] false saved₂) =
        store input (input ++ reply) [] false .zero := by
      rfl
    simpa only [h] using
      (Executes.atom (R := R) (size := size)
        reset (store input (input ++ reply) [] false saved₂))
  have hseq := Executes.seq hpeek
    (Executes.seq hcopy
      (Executes.seq hpeekScratch
        (Executes.seq hboth' hreset)))
  have hCost : 1+((4*input.length+1)+(1+((5*input.reverse.length+1)+1)))=
      9*input.length+5 := by rw [List.length_reverse]; omega
  rw [hCost] at hseq
  simpa only [program] using hseq

/-- Duplicating into an initially empty solver port is a special case. -/
theorem program_exec (size : ℕ) (input : List Symbol) :
    Executes R size program
      (store input [] [] false .zero)
      (store input input [] false .zero)
      (9 * input.length + 5) := by
  simpa using program_exec_prefix size input []

end FairDivision.Optimization.LaxExactLPQueryDuplicateTM2
