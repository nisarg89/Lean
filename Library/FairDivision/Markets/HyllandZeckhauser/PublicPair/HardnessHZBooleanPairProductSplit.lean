import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZBooleanPairProductProgram
import Mathlib.Tactic

/-!
# Exact finite stack source/answer splitter trace

The source scan stops at the unique spare `zero` cell and duplicates
all preceding cells. The answer scan then consumes every remaining
symbol. These are executions of the fixed stack program, for an
arbitrary call relation and any call-size allowance; neither scan
invokes a library machine.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZBooleanPairProductProgram

open Lax759944.BinaryWordEncoding
open LiteralBitEmitterRAM
open Lax218471.Subroutine
open Lax218471.Programs

/-- Explicit visible stacks for the local trace proofs. -/
def store
    (st : Control)
    (input sourceReverse sourceCopyReverse source sourceCopy
      answerReverse answer scratch output : List Symbol) :
    Store (fun _ : Port => Symbol) Control where
  state := st
  stk
    | .input => input
    | .sourceReverse => sourceReverse
    | .source => source
    | .sourceCopyReverse => sourceCopyReverse
    | .sourceCopy => sourceCopy
    | .answerReverse => answerReverse
    | .answer => answer
    | .scratch => scratch
    | .output => output

private theorem executesAtomOfApply
    (R : Unit → List Symbol → List Symbol → Prop) (size : ℕ)
    {op : Op Port Symbol Control}
    {before after : Store (fun _ : Port => Symbol) Control}
    (h : op.apply before = after) :
    Executes R size (.atom op) before after 1 := by
  rw [← h]
  exact Executes.atom op before

/-- One physical source-symbol iteration copies its cell twice and
updates the finite peek register with the next input cell. -/
theorem splitSourceStep_exec
    (R : Unit → List Symbol → List Symbol → Prop)
    (size : ℕ)
    (a : Symbol) (tail sr scr src srcCopy ar ans scratch out : List Symbol) :
    Executes R size splitSourceStep
      (store (some a) (a :: tail) sr scr src srcCopy
        ar ans scratch out)
      (store tail.head? tail (a :: sr) (a :: scr)
        src srcCopy ar ans scratch out) 4 := by
  let s₀ := store (some a) (a :: tail) sr scr src srcCopy
    ar ans scratch out
  let s₁ := store (some a) tail sr scr src srcCopy
    ar ans scratch out
  let s₂ := store (some a) tail (a :: sr) scr src srcCopy
    ar ans scratch out
  let s₃ := store (some a) tail (a :: sr) (a :: scr)
    src srcCopy ar ans scratch out
  let s₄ := store tail.head? tail (a :: sr) (a :: scr)
    src srcCopy ar ans scratch out
  have hpop : Executes R size
      (.atom (.pop .input (fun _ x => x))) s₀ s₁ 1 := by
    apply executesAtomOfApply
    simp only [s₀, s₁, store, Op.apply]
    congr 1
    funext port
    cases port <;> rfl
  have hcopy₁ : Executes R size
      (.atom (.push .sourceReverse
        (fun st => st.getD .separator))) s₁ s₂ 1 := by
    apply executesAtomOfApply
    simp only [s₁, s₂, store, Op.apply]
    congr 1
    funext port
    cases port <;> rfl
  have hcopy₂ : Executes R size
      (.atom (.push .sourceCopyReverse
        (fun st => st.getD .separator))) s₂ s₃ 1 := by
    apply executesAtomOfApply
    simp only [s₂, s₃, store, Op.apply]
    congr 1
    funext port
    cases port <;> rfl
  have hpeek : Executes R size
      (.atom (.peek .input (fun _ x => x))) s₃ s₄ 1 := by
    simpa [s₃, s₄, store, Op.apply, Function.update] using
      (Executes.atom
        (Op.peek Port.input (fun _ x => x)) s₃)
  simpa [splitSourceStep, s₀, s₄, Nat.add_assoc] using
    hpop.seq (hcopy₁.seq (hcopy₂.seq hpeek))

/-- The source loop has one fixed four-atom body per source symbol
and stops exactly at the first spare zero delimiter. -/
theorem splitSourceLoop_exec
    (R : Unit → List Symbol → List Symbol → Prop)
    (size : ℕ)
    («prefix» tail sr scr src srcCopy ar ans scratch out : List Symbol)
    (hzero : Symbol.zero ∉ «prefix») :
    Executes R size
      (.loop (fun st : Control => st != some .zero)
        splitSourceStep)
      (store («prefix» ++ .zero :: tail).head?
        («prefix» ++ .zero :: tail) sr scr src srcCopy
        ar ans scratch out)
      (store (some .zero) (.zero :: tail)
        («prefix».reverse ++ sr)
        («prefix».reverse ++ scr)
        src srcCopy ar ans scratch out)
      (5 * «prefix».length + 1) := by
  induction «prefix» generalizing sr scr with
  | nil =>
      simpa [store] using
        (Executes.loop_false
          (R := R) (size := size)
          (s := store (some Symbol.zero)
            (Symbol.zero :: tail) sr scr src srcCopy
            ar ans scratch out)
          (p := splitSourceStep)
          (b := fun st : Control => st != some .zero)
          (by rfl))
  | cons a rest ih =>
      have ha : a ≠ Symbol.zero := by
        intro h
        apply hzero
        simp [h]
      have hrest : Symbol.zero ∉ rest := by
        intro h
        apply hzero
        simp [h]
      have hstep := splitSourceStep_exec R size a
        (rest ++ Symbol.zero :: tail) sr scr src srcCopy
        ar ans scratch out
      have hloop := ih (a :: sr) (a :: scr) hrest
      have hrun := Executes.loop_true
        (b := fun st : Control => st != some .zero)
        (by simp [store, ha]) hstep hloop
      have hclock : 4 + (5 * rest.length + 1) + 1 =
          5 * (a :: rest).length + 1 := by simp; omega
      rw [hclock] at hrun
      simpa [List.reverse_cons, List.append_assoc] using hrun

/-- After the splitter's initial peek and delimiter pop, the answer
word is untouched and both source copies are in reverse order. -/
theorem splitSource_exec
    (R : Unit → List Symbol → List Symbol → Prop)
    (size : ℕ)
    («prefix» tail sr scr src srcCopy ar ans scratch out : List Symbol)
    (hzero : Symbol.zero ∉ «prefix») :
    Executes R size splitSource
      (store none («prefix» ++ .zero :: tail)
        sr scr src srcCopy ar ans scratch out)
      (store none tail («prefix».reverse ++ sr)
        («prefix».reverse ++ scr)
        src srcCopy ar ans scratch out)
      (5 * «prefix».length + 3) := by
  have hpeek : Executes R size
      (.atom (.peek .input (fun _ x => x)))
      (store none («prefix» ++ .zero :: tail)
        sr scr src srcCopy ar ans scratch out)
      (store («prefix» ++ .zero :: tail).head?
        («prefix» ++ .zero :: tail)
        sr scr src srcCopy ar ans scratch out) 1 := by
    simpa [store, Op.apply] using
      (Executes.atom
        (Op.peek Port.input (fun _ x => x))
        (store none («prefix» ++ .zero :: tail)
          sr scr src srcCopy ar ans scratch out))
  have hloop := splitSourceLoop_exec R size
    «prefix» tail sr scr src srcCopy ar ans scratch out hzero
  have hpop : Executes R size
      (.atom (.pop .input (fun _ _ => none)))
      (store (some .zero) (.zero :: tail)
        («prefix».reverse ++ sr) («prefix».reverse ++ scr)
        src srcCopy ar ans scratch out)
      (store none tail
        («prefix».reverse ++ sr) («prefix».reverse ++ scr)
        src srcCopy ar ans scratch out) 1 := by
    apply executesAtomOfApply
    simp only [store, Op.apply]
    congr 1
    funext port
    cases port <;> rfl
  have hrun := hpeek.seq (hloop.seq hpop)
  have hclock : 1 + ((5 * «prefix».length + 1) + 1) =
      5 * «prefix».length + 3 := by omega
  rw [hclock] at hrun
  exact hrun

end HZBooleanPairProductProgram
end FairDivision.FE.Hardness

namespace FairDivision.FE.Hardness
namespace HZBooleanPairProductProgram

open Lax759944.BinaryWordEncoding
open Lax218471.Subroutine
open Lax218471.Programs
open HZBooleanPairSymbolDelimiter LiteralBitEmitterRAM

/-- One answer-symbol iteration consumes and saves exactly one cell. -/
theorem splitAnswerStep_exec
    (R : Unit → List Symbol → List Symbol → Prop)
    (size : ℕ)
    (a : Symbol) (tail sr scr src srcCopy ar ans scratch out : List Symbol) :
    Executes R size splitAnswerStep
      (store (some a) (a :: tail) sr scr src srcCopy
        ar ans scratch out)
      (store tail.head? tail sr scr src srcCopy
        (a :: ar) ans scratch out) 3 := by
  let s₀ := store (some a) (a :: tail) sr scr src srcCopy
    ar ans scratch out
  let s₁ := store (some a) tail sr scr src srcCopy
    ar ans scratch out
  let s₂ := store (some a) tail sr scr src srcCopy
    (a :: ar) ans scratch out
  let s₃ := store tail.head? tail sr scr src srcCopy
    (a :: ar) ans scratch out
  have hpop : Executes R size
      (.atom (.pop .input (fun _ x => x))) s₀ s₁ 1 := by
    apply executesAtomOfApply
    simp only [s₀, s₁, store, Op.apply]
    congr 1
    funext port
    cases port <;> rfl
  have hcopy : Executes R size
      (.atom (.push .answerReverse
        (fun st => st.getD .separator))) s₁ s₂ 1 := by
    apply executesAtomOfApply
    simp only [s₁, s₂, store, Op.apply]
    congr 1
    funext port
    cases port <;> rfl
  have hpeek : Executes R size
      (.atom (.peek .input (fun _ x => x))) s₂ s₃ 1 := by
    apply executesAtomOfApply
    rfl
  simpa [splitAnswerStep, s₀, s₃, Nat.add_assoc] using
    hpop.seq (hcopy.seq hpeek)

/-- The answer loop consumes its whole Boolean-symbol suffix and
records its reverse in a private stack. -/
theorem splitAnswerLoop_exec
    (R : Unit → List Symbol → List Symbol → Prop)
    (size : ℕ)
    (answer sr scr src srcCopy ar ans scratch out : List Symbol) :
    Executes R size (.loop Option.isSome splitAnswerStep)
      (store answer.head? answer sr scr src srcCopy
        ar ans scratch out)
      (store none [] sr scr src srcCopy
        (answer.reverse ++ ar) ans scratch out)
      (4 * answer.length + 1) := by
  induction answer generalizing ar with
  | nil =>
      simpa [store] using
        (Executes.loop_false
          (R := R) (size := size)
          (s := store none [] sr scr src srcCopy
            ar ans scratch out)
          (p := splitAnswerStep)
          (b := Option.isSome)
          (by rfl))
  | cons a rest ih =>
      have hstep := splitAnswerStep_exec R size a rest
        sr scr src srcCopy ar ans scratch out
      have hloop := ih (a :: ar)
      have hrun := Executes.loop_true (b := Option.isSome)
        (by rfl) hstep hloop
      have hclock : 3 + (4 * rest.length + 1) + 1 =
          4 * (a :: rest).length + 1 := by simp; omega
      rw [hclock] at hrun
      simpa [List.reverse_cons, List.append_assoc] using hrun

/-- Exact answer scan including its first peek. -/
theorem splitAnswer_exec
    (R : Unit → List Symbol → List Symbol → Prop)
    (size : ℕ)
    (answer sr scr src srcCopy ar ans scratch out : List Symbol) :
    Executes R size splitAnswer
      (store none answer sr scr src srcCopy
        ar ans scratch out)
      (store none [] sr scr src srcCopy
        (answer.reverse ++ ar) ans scratch out)
      (4 * answer.length + 2) := by
  have hpeek : Executes R size
      (.atom (.peek .input (fun _ x => x)))
      (store none answer sr scr src srcCopy
        ar ans scratch out)
      (store answer.head? answer sr scr src srcCopy
        ar ans scratch out) 1 := by
    simpa [store, Op.apply] using
      (Executes.atom
        (Op.peek Port.input (fun _ x => x))
        (store none answer sr scr src srcCopy
          ar ans scratch out))
  have hloop := splitAnswerLoop_exec R size
    answer sr scr src srcCopy ar ans scratch out
  have hrun := hpeek.seq hloop
  have hclock : 1 + (4 * answer.length + 1) =
      4 * answer.length + 2 := by omega
  rw [hclock] at hrun
  exact hrun

/-- The two fixed scans split a paired Boolean-symbol input exactly;
no source-circuit or HZ-answer promise is used. -/
theorem splitPair_exec
    (R : Unit → List Symbol → List Symbol → Prop)
    (size : ℕ)
    (source answer : List Bool) :
    let a := encode (bitWords source)
    let b := encode (bitWords answer)
    Executes R size (.seq splitSource splitAnswer)
      (store none (pairSymbols source answer)
        [] [] [] [] [] [] [] [])
      (store none [] a.reverse a.reverse
        [] [] b.reverse [] [] [])
      (5 * a.length + 4 * b.length + 5) := by
  let a := encode (bitWords source)
  let b := encode (bitWords answer)
  have hsource := splitSource_exec R size a b
    [] [] [] [] [] [] [] []
    (zero_not_mem_encode_bitWords source)
  simp only [List.append_nil] at hsource
  have hanswer := splitAnswer_exec R size b
    a.reverse a.reverse [] [] [] [] [] []
  have hrun := hsource.seq hanswer
  have hclock : (5 * a.length + 3) + (4 * b.length + 2) =
      5 * a.length + 4 * b.length + 5 := by omega
  rw [hclock] at hrun
  simpa [pairSymbols, a, b, List.append_assoc] using hrun

end HZBooleanPairProductProgram
end FairDivision.FE.Hardness
