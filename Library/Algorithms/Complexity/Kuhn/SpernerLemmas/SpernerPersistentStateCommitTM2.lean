import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerPersistentStackCopyTM2
import Mathlib.Tactic

/-!
# Commit an updated FE controller state after an LP reply

After the update routine reads the merged persistent-state/reply stream,
port 0 still contains the old state and port 1 contains the new state.
This fixed three-port program clears port 0, reverses port 1 through
scratch, then restores it to port 0 in its original order. The source
cost is `3s+8t+7` for old length `s` and new length `t`; no operation
has a variable-size finite-control state.

 The update
routine which *produces* the new state is a separate obligation.
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerPersistentStateCommitTM2

open Lax759944.BinaryWordEncoding
open Lax218471.Programs Lax218471.Subroutine
open FairDivision.FE.SpernerPersistentStackCopyTM2

private def popOld : Op Port Symbol Control :=
  .pop 0 (fun state _ => state)
private def popNew : Op Port Symbol Control :=
  .pop 1 (fun state x => (state.1, x.getD .zero))
private def popScratch : Op Port Symbol Control :=
  .pop 2 (fun state x => (state.1, x.getD .zero))
private def pushScratch : Op Port Symbol Control :=
  .push 2 (fun state => state.2)
private def pushOld : Op Port Symbol Control :=
  .push 0 (fun state => state.2)
private def peekOld : Op Port Symbol Control :=
  .peek 0 (fun state x => (x.isSome, state.2))
private def peekNew : Op Port Symbol Control :=
  .peek 1 (fun state x => (x.isSome, state.2))
private def peekScratch : Op Port Symbol Control :=
  .peek 2 (fun state x => (x.isSome, state.2))
private def reset : Op Port Symbol Control :=
  .load (fun _ => (false, Symbol.zero))

private def clearBody : Program Port Symbol Control Empty :=
  .seq (.atom popOld) (.atom peekOld)
private def toScratchBody : Program Port Symbol Control Empty :=
  .seq (.atom popNew)
    (.seq (.atom pushScratch) (.atom peekNew))
private def toOldBody : Program Port Symbol Control Empty :=
  .seq (.atom popScratch)
    (.seq (.atom pushOld) (.atom peekScratch))

private theorem clearBody_exec (bit saved : Symbol)
    (old new scratch : List Symbol) :
    Executes noCalls 0 clearBody
      (store (bit :: old) new scratch true saved)
      (store old new scratch old.head?.isSome saved) 2 := by
  let s := store (bit :: old) new scratch true saved
  let middle := popOld.apply s
  have hpop : Executes noCalls 0 (.atom popOld) s middle 1 :=
    Executes.atom popOld s
  have hpeek : Executes noCalls 0 (.atom peekOld) middle
      (peekOld.apply middle) 1 := Executes.atom peekOld middle
  have hresult : peekOld.apply middle =
      store old new scratch old.head?.isSome saved := by
    simp only [s, middle, store, popOld, peekOld, Op.apply]
    congr 1
    funext k
    fin_cases k <;> simp
  rw [hresult] at hpeek
  simpa [clearBody, s, middle] using Executes.seq hpop hpeek

private theorem toScratchBody_exec (bit saved : Symbol)
    (old new scratch : List Symbol) :
    Executes noCalls 0 toScratchBody
      (store old (bit :: new) scratch true saved)
      (store old new (bit :: scratch) new.head?.isSome bit) 3 := by
  let s := store old (bit :: new) scratch true saved
  let s₁ := popNew.apply s
  let s₂ := pushScratch.apply s₁
  have h₁ : Executes noCalls 0 (.atom popNew) s s₁ 1 :=
    Executes.atom popNew s
  have h₂ : Executes noCalls 0 (.atom pushScratch) s₁ s₂ 1 :=
    Executes.atom pushScratch s₁
  have h₃ : Executes noCalls 0 (.atom peekNew) s₂
      (peekNew.apply s₂) 1 := Executes.atom peekNew s₂
  have hresult : peekNew.apply s₂ =
      store old new (bit :: scratch) new.head?.isSome bit := by
    simp only [s, s₁, s₂, store, popNew, pushScratch, peekNew, Op.apply]
    congr 1
    funext k
    fin_cases k <;> simp
  rw [hresult] at h₃
  simpa [toScratchBody, s, s₁, s₂] using
    Executes.seq h₁ (Executes.seq h₂ h₃)

private theorem toOldBody_exec (bit saved : Symbol)
    (old new scratch : List Symbol) :
    Executes noCalls 0 toOldBody
      (store old new (bit :: scratch) true saved)
      (store (bit :: old) new scratch scratch.head?.isSome bit) 3 := by
  let s := store old new (bit :: scratch) true saved
  let s₁ := popScratch.apply s
  let s₂ := pushOld.apply s₁
  have h₁ : Executes noCalls 0 (.atom popScratch) s s₁ 1 :=
    Executes.atom popScratch s
  have h₂ : Executes noCalls 0 (.atom pushOld) s₁ s₂ 1 :=
    Executes.atom pushOld s₁
  have h₃ : Executes noCalls 0 (.atom peekScratch) s₂
      (peekScratch.apply s₂) 1 := Executes.atom peekScratch s₂
  have hresult : peekScratch.apply s₂ =
      store (bit :: old) new scratch scratch.head?.isSome bit := by
    simp only [s, s₁, s₂, store, popScratch, pushOld, peekScratch, Op.apply]
    congr 1
    funext k
    fin_cases k <;> simp
  rw [hresult] at h₃
  simpa [toOldBody, s, s₁, s₂] using
    Executes.seq h₁ (Executes.seq h₂ h₃)

private theorem clearCore (old new scratch : List Symbol)
    (saved : Symbol) :
    Executes noCalls 0
      (.loop (fun state : Control => state.1) clearBody)
      (store old new scratch old.head?.isSome saved)
      (store [] new scratch false saved)
      (3 * old.length + 1) := by
  induction old generalizing saved with
  | nil =>
      have h : Executes noCalls 0
          (.loop (fun state : Control => state.1) clearBody)
          (store [] new scratch false saved)
          (store [] new scratch false saved) 1 :=
        Executes.loop_false (by rfl)
      simpa using h
  | cons bit rest ih =>
      have hstep := clearBody_exec bit saved rest new scratch
      have htail := ih saved
      have hloop : Executes noCalls 0
          (.loop (fun state : Control => state.1) clearBody)
          (store (bit :: rest) new scratch true saved)
          (store [] new scratch false saved)
          (2 + (3 * rest.length + 1) + 1) :=
        Executes.loop_true (by rfl) hstep htail
      have hclock : 3 * (bit :: rest).length + 1 =
          2 + (3 * rest.length + 1) + 1 := by
        simp only [List.length_cons]
        omega
      rw [hclock]
      simpa using hloop

private theorem toScratchCore (old new scratch : List Symbol)
    (saved : Symbol) :
    ∃ saved', Executes noCalls 0
      (.loop (fun state : Control => state.1) toScratchBody)
      (store old new scratch new.head?.isSome saved)
      (store old [] (new.reverse ++ scratch) false saved')
      (4 * new.length + 1) := by
  induction new generalizing scratch saved with
  | nil =>
      refine ⟨saved, ?_⟩
      have h : Executes noCalls 0
          (.loop (fun state : Control => state.1) toScratchBody)
          (store old [] scratch false saved)
          (store old [] scratch false saved) 1 :=
        Executes.loop_false (by rfl)
      simpa using h
  | cons bit rest ih =>
      have hstep := toScratchBody_exec bit saved old rest scratch
      obtain ⟨saved', htail⟩ := ih (bit :: scratch) bit
      have hloop : Executes noCalls 0
          (.loop (fun state : Control => state.1) toScratchBody)
          (store old (bit :: rest) scratch true saved)
          (store old [] (rest.reverse ++ bit :: scratch)
            false saved')
          (3 + (4 * rest.length + 1) + 1) :=
        Executes.loop_true (by rfl) hstep htail
      refine ⟨saved', ?_⟩
      convert hloop using 1 <;>
        simp [List.reverse_cons, List.append_assoc] <;> omega

private theorem toOldCore (scratch old new : List Symbol)
    (saved : Symbol) :
    ∃ saved', Executes noCalls 0
      (.loop (fun state : Control => state.1) toOldBody)
      (store old new scratch scratch.head?.isSome saved)
      (store (scratch.reverse ++ old) new [] false saved')
      (4 * scratch.length + 1) := by
  induction scratch generalizing old saved with
  | nil =>
      refine ⟨saved, ?_⟩
      have h : Executes noCalls 0
          (.loop (fun state : Control => state.1) toOldBody)
          (store old new [] false saved)
          (store old new [] false saved) 1 :=
        Executes.loop_false (by rfl)
      simpa using h
  | cons bit rest ih =>
      have hstep := toOldBody_exec bit saved old new rest
      obtain ⟨saved', htail⟩ := ih (bit :: old) bit
      have hloop : Executes noCalls 0
          (.loop (fun state : Control => state.1) toOldBody)
          (store old new (bit :: rest) true saved)
          (store (rest.reverse ++ bit :: old) new []
            false saved')
          (3 + (4 * rest.length + 1) + 1) :=
        Executes.loop_true (by rfl) hstep htail
      refine ⟨saved', ?_⟩
      convert hloop using 1 <;>
        simp [List.reverse_cons, List.append_assoc] <;> omega

/-- Fixed code with three length-dependent loops. -/
def program : Program Port Symbol Control Empty :=
  .seq (.atom peekOld)
    (.seq (.loop (fun state => state.1) clearBody)
      (.seq (.atom peekNew)
        (.seq (.loop (fun state => state.1) toScratchBody)
          (.seq (.atom peekScratch)
            (.seq (.loop (fun state => state.1) toOldBody)
              (.atom reset))))))

/-- Exact source cost for replacing old persistent state by new state. -/
theorem program_exec (old new : List Symbol) :
    Executes noCalls 0 program
      (store old new [] false .zero)
      (store new [] [] false .zero)
      (3 * old.length + 8 * new.length + 7) := by
  have hpeekOld : Executes noCalls 0 (.atom peekOld)
      (store old new [] false .zero)
      (store old new [] old.head?.isSome .zero) 1 := by
    have h : peekOld.apply (store old new [] false .zero) =
        store old new [] old.head?.isSome .zero := by
      simp only [peekOld, store, Op.apply]
      congr 1
    simpa only [h] using
      (Executes.atom (R := noCalls) (size := 0)
        peekOld (store old new [] false .zero))
  have hclear := clearCore old new [] .zero
  have hpeekNew : Executes noCalls 0 (.atom peekNew)
      (store [] new [] false .zero)
      (store [] new [] new.head?.isSome .zero) 1 := by
    have h : peekNew.apply (store [] new [] false .zero) =
        store [] new [] new.head?.isSome .zero := by
      simp only [peekNew, store, Op.apply]
      congr 1
    simpa only [h] using
      (Executes.atom (R := noCalls) (size := 0)
        peekNew (store [] new [] false .zero))
  obtain ⟨saved₁, hscratch⟩ := toScratchCore [] new [] .zero
  have hscratch' : Executes noCalls 0
      (.loop (fun state : Control => state.1) toScratchBody)
      (store [] new [] new.head?.isSome .zero)
      (store [] [] new.reverse false saved₁)
      (4 * new.length + 1) := by
    simpa using hscratch
  have hpeekScratch : Executes noCalls 0 (.atom peekScratch)
      (store [] [] new.reverse false saved₁)
      (store [] [] new.reverse new.reverse.head?.isSome saved₁) 1 := by
    have h : peekScratch.apply
        (store [] [] new.reverse false saved₁) =
        store [] [] new.reverse new.reverse.head?.isSome saved₁ := by
      simp only [peekScratch, store, Op.apply]
      congr 1
    simpa only [h] using
      (Executes.atom (R := noCalls) (size := 0)
        peekScratch (store [] [] new.reverse false saved₁))
  obtain ⟨saved₂, hold⟩ := toOldCore new.reverse [] [] saved₁
  have hold' : Executes noCalls 0
      (.loop (fun state : Control => state.1) toOldBody)
      (store [] [] new.reverse new.reverse.head?.isSome saved₁)
      (store new [] [] false saved₂)
      (4 * new.reverse.length + 1) := by
    simpa using hold
  have hreset : Executes noCalls 0 (.atom reset)
      (store new [] [] false saved₂)
      (store new [] [] false .zero) 1 := by
    have h : reset.apply (store new [] [] false saved₂) =
        store new [] [] false .zero := by
      simp only [reset, store, Op.apply]
    simpa only [h] using
      (Executes.atom (R := noCalls) (size := 0)
        reset (store new [] [] false saved₂))
  have hseq := Executes.seq hpeekOld
    (Executes.seq hclear
      (Executes.seq hpeekNew
        (Executes.seq hscratch'
          (Executes.seq hpeekScratch
            (Executes.seq hold' hreset)))))
  convert hseq using 1 <;> simp only [program, List.length_reverse] <;> omega

end FairDivision.FE.SpernerPersistentStateCommitTM2
