import FairDivision.Computation.Optimization.Convexity.TypedContextCall
import FairDivision.Computation.Optimization.Convexity.FiniteWeightedCallFree
import FairDivision.Computation.Optimization.Convexity.FinitePointwiseComposition

/-!
# Retaining the original source at the actual callee clock

This is the existing three-port copier/call/commit controller, with its
literal call charged at the supplied actual per-input clock. Its finite
code does not contain a univariate majorant or depend on the input. It is
used when a dimension-sensitive reservoir must be appended to its source.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace FairDivision.Optimization.TypedContextCallPointwise

open Lax759944.BinaryWordEncoding
open Lax218471.Programs Lax218471.Subroutine Lax218471.PolynomialTime
open Lax218471.Substitution
open FairDivision.FE.SpernerPersistentStackCopyTM2
open FinitePointwiseRuntime FiniteWeightedCompiler

variable {α β : Type} {ea : α → List Symbol} {eb : β → List Symbol}
  {f : α → β} {bound : α → ℕ}

/-- The exact physical copier/call/commit trace, retaining the source word. -/
theorem weighted_exec (computer : Computer ea eb f bound) (a : α) :
    WeightedExecutes (fun _ : Unit => FiniteAux.ofComputer computer) TypedContextCall.program
      (ioStore (0 : Port) (false, Symbol.zero) (ea a))
      (ioStore (0 : Port) (false, Symbol.zero) (ea a ++ eb (f a)))
      (bound a + 31 * (ea a).length + 10 * (eb (f a)).length + 21) := by
  let library := fun _ : Unit => FiniteAux.ofComputer computer
  let R := fun _ : Unit => Graph ea eb f
  let size := (ea a).length + (eb (f a)).length
  have hCopy := WeightedExecutes.of_callFree library
    (LaxExactLPQueryDuplicateTM2.program_exec (R := R) size (ea a)) (by repeat' constructor)
  have hPrefix := WeightedExecutes.of_callFree library
    (LaxExactLPQueryDuplicateTM2.program_exec_prefix (R := R) size (ea a) (eb (f a)))
    (by repeat' constructor)
  have hCommitSource := LaxNoCallProgramLift.lift_exec R
    (FairDivision.FE.SpernerPersistentStateCommitTM2.program_exec (ea a) (ea a ++ eb (f a)))
    (targetSize := size)
  have hCommit := WeightedExecutes.of_callFree library hCommitSource (by repeat' constructor)
  have hCall := WeightedExecutes.call (library := library) () (1 : Port)
    (store (ea a) (ea a) [] false .zero) (eb (f a)) (bound a)
    (by simpa [library, FiniteAux.ofComputer, store] using computer.outputsFun a)
  have hAfter :
      (⟨(store (ea a) (ea a) [] false .zero).state, Function.update
        (store (ea a) (ea a) [] false .zero).stk 1 (eb (f a))⟩ : CopyStore) =
      store (ea a) (eb (f a)) [] false .zero := by
    apply congrArg (fun stk : Port→List Symbol=>
      (⟨(false,Symbol.zero),stk⟩ : CopyStore))
    funext k
    fin_cases k <;> simp [store,Function.update]
  rw [hAfter] at hCall
  have hStart : ioStore (0 : Port) (false, Symbol.zero) (ea a) =
      store (ea a) [] [] false .zero := by
    apply congrArg (fun stk : Port→List Symbol=>
      (⟨(false,Symbol.zero),stk⟩ : CopyStore))
    funext k
    fin_cases k <;> simp [ioStore,store,Function.update]
  have hFinish : store (ea a ++ eb (f a)) [] [] false .zero =
      ioStore (0 : Port) (false, Symbol.zero) (ea a ++ eb (f a)) := by
    apply congrArg (fun stk : Port→List Symbol=>
      (⟨(false,Symbol.zero),stk⟩ : CopyStore))
    funext k
    fin_cases k <;> simp [ioStore,store,Function.update]
  rw [hStart, ← hFinish]
  have hTrace := WeightedExecutes.seq hCopy
    (WeightedExecutes.seq hCall (WeightedExecutes.seq hPrefix hCommit))
  have hSource : (store (ea a) (ea a) [] false .zero).stk (1 : Port) = ea a := rfl
  have hCost : (9 * (ea a).length + 5) +
      (callCharge (bound a) (ea a) (eb (f a)) +
        ((9 * (ea a).length + 5) +
          (3 * (ea a).length + 8 * (ea a ++ eb (f a)).length + 7))) =
      bound a + 31 * (ea a).length + 10 * (eb (f a)).length + 21 := by
    simp only [callCharge, List.length_append]
    omega
  simpa only [TypedContextCall.program, library, hSource, hCost] using hTrace

/-- The full finite machine, at its actual call clock and literal linear
source/answer copying overhead. -/
noncomputable def computer (callee : Computer ea eb f bound) :
    Computer ea (fun a : α => ea a ++ eb (f a)) (fun a => a)
      (fun a => bound a + 31 * (ea a).length + 10 * (eb (f a)).length + 21) := by
  apply FiniteWeightedCompiler.compile (fun _ : Unit => FiniteAux.ofComputer callee)
    TypedContextCall.program (0 : Port) (0 : Port) (false, Symbol.zero)
    ea (fun a : α => ea a ++ eb (f a)) (fun a => a)
  intro a
  exact ⟨_, le_rfl, weighted_exec callee a⟩

end FairDivision.Optimization.TypedContextCallPointwise
