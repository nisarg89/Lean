import Lax218471.Programs
import Lax218471.Substitution
import Lax759944.BinaryWordEncoding
import Mathlib.Tactic

/-!
# Local finite-stack operations for retaining FE state across LP calls

A Lax subroutine call replaces just one stack. Before calling the exact
LP solver, the FE controller must retain its optimum/mask/edge state on
a different port. A future merge will prefix a copy of that state to
the reply while restoring the source. This module proves exact four-
and three-instruction source traces for the two transfer operations.
The variable-length loops and complete merge are separate.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerPersistentStackCopyTM2

open Lax759944.BinaryWordEncoding
open Lax218471.Programs Lax218471.Subroutine

abbrev Port := Fin 3
abbrev Control := Bool × Symbol
abbrev CopyStore := Store (fun _ : Port => Symbol) Control

def noCalls (i : Empty) : List Symbol → List Symbol → Prop := nomatch i

/-- Ports 0, 1, 2 hold persistent source, solver reply, and scratch. -/
def store (source reply scratch : List Symbol)
    (running : Bool) (saved : Symbol) : CopyStore :=
  ⟨(running, saved), ![source, reply, scratch]⟩

/-- The literal three-port representation agrees with the generic
single public input/output port. -/
theorem store_io (source : List Symbol) :
    store source [] [] false .zero =
      Lax218471.Substitution.ioStore (0 : Port) (false, Symbol.zero) source := by
  apply congrArg (fun stk : Port → List Symbol =>
    (⟨(false, Symbol.zero), stk⟩ : CopyStore))
  funext k
  fin_cases k <;> simp [store, Lax218471.Substitution.ioStore, Function.update]

/-- A call on port zero replaces precisely the public data word. -/
theorem store_replace_source (source reply scratch replacement : List Symbol)
    (running : Bool) (saved : Symbol) :
    (⟨(store source reply scratch running saved).state,
      Function.update (store source reply scratch running saved).stk 0 replacement⟩ : CopyStore) =
      store replacement reply scratch running saved := by
  apply congrArg (fun stk : Port → List Symbol =>
    (⟨(running, saved), stk⟩ : CopyStore))
  funext k
  fin_cases k <;> simp [store, Function.update]

/-- A call on port one retains the public source and private scratch. -/
theorem store_replace_reply (source reply scratch replacement : List Symbol)
    (running : Bool) (saved : Symbol) :
    (⟨(store source reply scratch running saved).state,
      Function.update (store source reply scratch running saved).stk 1 replacement⟩ : CopyStore) =
      store source replacement scratch running saved := by
  apply congrArg (fun stk : Port → List Symbol =>
    (⟨(running, saved), stk⟩ : CopyStore))
  funext k
  fin_cases k <;> simp [store, Function.update]

/-- Consuming one fuel token leaves the other ports and control intact. -/
theorem store_pop_reply (source reply scratch : List Symbol) (token : Symbol)
    (running : Bool) (saved : Symbol) :
    (Op.pop (1 : Port) (fun state _ => state)).apply
      (store source (token :: reply) scratch running saved) =
      store source reply scratch running saved := by
  change (⟨(running, saved), Function.update
    (store source (token :: reply) scratch running saved).stk 1 reply⟩ : CopyStore) = _
  exact store_replace_reply source (token :: reply) scratch reply running saved

private def popSource : Op Port Symbol Control :=
  .pop 0 (fun state x => (state.1, x.getD .zero))
private def pushReply : Op Port Symbol Control :=
  .push 1 (fun state => state.2)
private def pushScratch : Op Port Symbol Control :=
  .push 2 (fun state => state.2)
private def peekSource : Op Port Symbol Control :=
  .peek 0 (fun state x => (x.isSome, state.2))

/-- Copy one source head to reply and scratch, consuming it from source. -/
def copyOne : Program Port Symbol Control Empty :=
  .seq (.atom popSource)
    (.seq (.atom pushReply)
      (.seq (.atom pushScratch) (.atom peekSource)))

def copyOneOutput (s : CopyStore) : CopyStore :=
  peekSource.apply (pushScratch.apply
    (pushReply.apply (popSource.apply s)))

theorem copyOne_exec (s : CopyStore) :
    Executes noCalls 0 copyOne s (copyOneOutput s) 4 := by
  let s₁ := popSource.apply s
  let s₂ := pushReply.apply s₁
  let s₃ := pushScratch.apply s₂
  let s₄ := peekSource.apply s₃
  have h₁ : Executes noCalls 0 (.atom popSource) s s₁ 1 :=
    Executes.atom popSource s
  have h₂ : Executes noCalls 0 (.atom pushReply) s₁ s₂ 1 :=
    Executes.atom pushReply s₁
  have h₃ : Executes noCalls 0 (.atom pushScratch) s₂ s₃ 1 :=
    Executes.atom pushScratch s₂
  have h₄ : Executes noCalls 0 (.atom peekSource) s₃ s₄ 1 :=
    Executes.atom peekSource s₃
  simpa [copyOne, copyOneOutput, s₁, s₂, s₃, s₄] using
    Executes.seq h₁ (Executes.seq h₂ (Executes.seq h₃ h₄))

theorem copyOneOutput_spec (bit saved : Symbol)
    (source reply scratch : List Symbol) (running : Bool) :
    copyOneOutput
      (store (bit :: source) reply scratch running saved) =
      store source (bit :: reply) (bit :: scratch)
        source.head?.isSome bit := by
  simp only [copyOneOutput, store, popSource, pushReply,
    pushScratch, peekSource, Op.apply]
  congr 1
  funext k
  fin_cases k <;> simp

private def popScratch : Op Port Symbol Control :=
  .pop 2 (fun state x => (state.1, x.getD .zero))
private def pushSource : Op Port Symbol Control :=
  .push 0 (fun state => state.2)
private def peekScratch : Op Port Symbol Control :=
  .peek 2 (fun state x => (x.isSome, state.2))

/-- Restore one copied head to its persistent source. -/
def restoreOne : Program Port Symbol Control Empty :=
  .seq (.atom popScratch)
    (.seq (.atom pushSource) (.atom peekScratch))

def restoreOneOutput (s : CopyStore) : CopyStore :=
  peekScratch.apply (pushSource.apply (popScratch.apply s))

theorem restoreOne_exec (s : CopyStore) :
    Executes noCalls 0 restoreOne s (restoreOneOutput s) 3 := by
  let s₁ := popScratch.apply s
  let s₂ := pushSource.apply s₁
  let s₃ := peekScratch.apply s₂
  have h₁ : Executes noCalls 0 (.atom popScratch) s s₁ 1 :=
    Executes.atom popScratch s
  have h₂ : Executes noCalls 0 (.atom pushSource) s₁ s₂ 1 :=
    Executes.atom pushSource s₁
  have h₃ : Executes noCalls 0 (.atom peekScratch) s₂ s₃ 1 :=
    Executes.atom peekScratch s₂
  simpa [restoreOne, restoreOneOutput, s₁, s₂, s₃] using
    Executes.seq h₁ (Executes.seq h₂ h₃)

theorem restoreOneOutput_spec (bit saved : Symbol)
    (source reply scratch : List Symbol) (running : Bool) :
    restoreOneOutput
      (store source reply (bit :: scratch) running saved) =
      store (bit :: source) reply scratch
        scratch.head?.isSome bit := by
  simp only [restoreOneOutput, store, popScratch, pushSource,
    peekScratch, Op.apply]
  congr 1
  funext k
  fin_cases k <;> simp

end FairDivision.FE.SpernerPersistentStackCopyTM2
