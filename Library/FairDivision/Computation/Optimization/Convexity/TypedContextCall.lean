import ArithmeticPrograms.LinearProgramming.Machines.LaxExactLPQueryDuplicateTM2
import ArithmeticPrograms.LinearProgramming.LaxNoCallProgramLift
import ArithmeticPrograms.Machines.LaxFiniteSubstitution
import FairDivision.Computation.Optimization.Convexity.PolytimeDomainTransport
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerPersistentStateCommitTM2
import Lax218471Proofs.Combinators
import Mathlib.Tactic

/-!
# Retaining a canonical input around one finite subroutine

The input and output words of the subroutine are literal finite-alphabet
words. A fixed three-stack copier retains the input, the subroutine runs
on its own port, and a second copy prefixes the retained word to its
answer. The final commit empties both private ports. This is useful when
a reduction must keep its original instance while calculating auxiliary
prices or an expanded market.

This adapter introduces no arithmetic algorithm and no new subroutine
assumption: its only premise is the supplied finite polynomial-time
computer.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.TypedContextCall

open Lax759944.BinaryWordEncoding
open Lax218471.Programs Lax218471.Subroutine Lax218471.PolynomialTime
open Lax218471.Substitution
open FairDivision.Optimization.FiniteTM2
open FairDivision.FE.SpernerPersistentStackCopyTM2
open Polynomial

variable {α β : Type}

/-- The canonical input is followed, in its original order, by the actual
answer of the supplied routine. -/
def frame (ea : α → List Symbol) (eb : β → List Symbol)
    (f : α → β) (a : α) : List Symbol := ea a ++ eb (f a)

private def contract (ea : α → List Symbol) (eb : β → List Symbol)
    (f : α → β) (_ : Unit) : List Symbol → List Symbol → Prop :=
  Graph ea eb f

/-- Both copies are call-free; the middle call uses the supplied routine. -/
def program : Program Port Symbol Control Unit :=
  .seq LaxExactLPQueryDuplicateTM2.program
    (.seq (.call () 1)
      (.seq LaxExactLPQueryDuplicateTM2.program
        (LaxNoCallProgramLift.lift
          FairDivision.FE.SpernerPersistentStateCommitTM2.program)))

private theorem call_exec (ea : α → List Symbol) (eb : β → List Symbol)
    (f : α → β) (a : α) (size : ℕ)
    (hi : (ea a).length ≤ size) (ho : (eb (f a)).length ≤ size) :
    Executes (contract ea eb f) size (.call () (1 : Port))
      (store (ea a) (ea a) [] false .zero)
      (store (ea a) (eb (f a)) [] false .zero) 1 := by
  have hcall := Executes.call (R := contract ea eb f) (σ := Control)
    () (1 : Port) (store (ea a) (ea a) [] false .zero)
    (eb (f a)) ⟨a, rfl, rfl⟩ (by simpa [store] using hi) ho
  have hs :
      (⟨(store (ea a) (ea a) [] false .zero).state, Function.update
        (store (ea a) (ea a) [] false .zero).stk 1 (eb (f a))⟩ : CopyStore) =
      store (ea a) (eb (f a)) [] false .zero := by
    apply congrArg (fun stk : Port→List Symbol=>
      (⟨(false,Symbol.zero),stk⟩ : CopyStore))
    funext k
    fin_cases k <;> simp [store,Function.update]
  simpa only [hs] using hcall

theorem program_exec (ea : α → List Symbol) (eb : β → List Symbol)
    (f : α → β) (a : α) (size : ℕ)
    (hi : (ea a).length ≤ size) (ho : (eb (f a)).length ≤ size) :
    Executes (contract ea eb f) size program
      (ioStore (0 : Port) (false, Symbol.zero) (ea a))
      (ioStore (0 : Port) (false, Symbol.zero) (frame ea eb f a))
      (21 * (ea a).length + 8 * (frame ea eb f a).length + 18) := by
  have hStart : ioStore (0 : Port) (false, Symbol.zero) (ea a) =
      store (ea a) [] [] false .zero := by
    apply congrArg (fun stk : Port→List Symbol=>
      (⟨(false,Symbol.zero),stk⟩ : CopyStore))
    funext k
    fin_cases k <;> simp [ioStore,store,Function.update]
  have hFinish : store (frame ea eb f a) [] [] false .zero =
      ioStore (0 : Port) (false, Symbol.zero) (frame ea eb f a) := by
    apply congrArg (fun stk : Port→List Symbol=>
      (⟨(false,Symbol.zero),stk⟩ : CopyStore))
    funext k
    fin_cases k <;> simp [ioStore,store,Function.update]
  have hCopy := LaxExactLPQueryDuplicateTM2.program_exec
    (R := contract ea eb f) size (ea a)
  have hCall := call_exec ea eb f a size hi ho
  have hPrefix := LaxExactLPQueryDuplicateTM2.program_exec_prefix
    (R := contract ea eb f) size (ea a) (eb (f a))
  have hCommit : Executes (contract ea eb f) size
      (LaxNoCallProgramLift.lift
        FairDivision.FE.SpernerPersistentStateCommitTM2.program)
      (store (ea a) (frame ea eb f a) [] false .zero)
      (store (frame ea eb f a) [] [] false .zero)
      (3 * (ea a).length + 8 * (frame ea eb f a).length + 7) :=
    LaxNoCallProgramLift.lift_exec (contract ea eb f)
      (FairDivision.FE.SpernerPersistentStateCommitTM2.program_exec
        (ea a) (frame ea eb f a)) (targetSize := size)
  rw [hStart, ← hFinish]
  have htrace := Executes.seq hCopy
    (Executes.seq hCall (Executes.seq hPrefix hCommit))
  have hCost :
      (9*(ea a).length+5)+(1+((9*(ea a).length+5)+
        (3*(ea a).length+8*(frame ea eb f a).length+7)))=
      21*(ea a).length+8*(frame ea eb f a).length+18 := by omega
  rw [hCost] at htrace
  simpa only [program] using htrace

/-- The resulting machine retains all concrete finite working alphabets of
the supplied routine. Its tape is the input followed by the actual answer. -/
theorem finitePolytime {ea : α → List Symbol} {eb : β → List Symbol}
    {f : α → β} (hf : FinitePolytime ea eb f) :
    FinitePolytime ea (frame ea eb f) (fun a => a) := by
  have hLibrary : ∀ i, Nonempty
      (FiniteImplementation (contract ea eb f i)) := by
    intro i
    exact hf.graph_realizable
  obtain ⟨p, hp⟩ := Lax218471Proofs.Combinators.output_size hf.toPolytime
  let frameP : Polynomial ℕ := X + p
  let stackP : Polynomial ℕ := X + p + frameP
  let stepsP : Polynomial ℕ := 21 * X + 8 * frameP + 18
  apply LaxFiniteSubstitution.polytime (contract ea eb f) hLibrary
    program (0 : Port) (0 : Port) (false, Symbol.zero)
    ea (frame ea eb f) (fun a => a) stepsP stackP
  intro a
  let L := (ea a).length
  have hOutput : (eb (f a)).length ≤ p.eval L := hp a
  have hFrame : (frame ea eb f a).length ≤ frameP.eval L := by
    simp only [frame, List.length_append, frameP, eval_add, eval_X]
    exact Nat.add_le_add_left hOutput L
  have hInputSize : (ea a).length ≤ stackP.eval L := by
    simp only [stackP, eval_add, eval_X]
    omega
  have hOutputSize : (eb (f a)).length ≤ stackP.eval L := by
    simp only [stackP, eval_add, eval_X]
    omega
  refine ⟨21 * L + 8 * (frame ea eb f a).length + 18, ?_, ?_⟩
  · change 21*L+8*(frame ea eb f a).length+18≤stepsP.eval L
    simp only [stepsP,eval_add,eval_mul,eval_ofNat,eval_X]
    omega
  · exact program_exec ea eb f a _ hInputSize hOutputSize

/-- Natural-word specialization. Proof fields of a canonical input remain
off tape; the retained words are exactly those originally supplied. -/
theorem finitePolytime_words (input output : α → List ℕ)
    (hf : FinitePolytime (fun a => encode (input a)) encode output) :
    FinitePolytime (fun a => encode (input a))
      (fun a => encode (input a ++ output a)) (fun a => a) := by
  apply PolytimeDomainTransport.finiteChangeOutput (finitePolytime hf)
  intro a
  simp [frame, encode, List.flatMap_append]

end FairDivision.Optimization.TypedContextCall
