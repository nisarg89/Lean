import FairDivision.Computation.Optimization.Convexity.TypedContextCall
import ArithmeticPrograms.LinearProgramming.LaxCallIndexMap

/-! Two actual finite subroutines on the same canonical source word, with
literal ordered concatenation of their replies. Both calls and every copy
are part of the fixed structured machine. Source writing only. -/

set_option autoImplicit false

namespace FairDivision.Optimization.TypedParallelCall

open FairDivision.Optimization FiniteTM2
open FairDivision.FE.SpernerPersistentStackCopyTM2
open Lax759944.BinaryWordEncoding
open Lax218471.Programs Lax218471.Subroutine Lax218471.PolynomialTime
open Lax218471.Substitution Polynomial

variable {α : Type}

private def contract (input left right : α → List Symbol) (b : Bool) :
    List Symbol → List Symbol → Prop :=
  if b then Graph input (id : List Symbol → List Symbol) right
  else Graph input (id : List Symbol → List Symbol) left

def program : Program Port Symbol Control Bool :=
  .seq (LaxCallIndexMap.map (fun _ : Unit => false) LaxExactLPQueryDuplicateTM2.program)
    (.seq (.call false 0) (.seq (.call true 1)
      (.seq (LaxCallIndexMap.map (fun _ : Unit => false) LaxExactLPQueryDuplicateTM2.program)
        (LaxNoCallProgramLift.lift FairDivision.FE.SpernerPersistentStateCommitTM2.program))))

theorem program_exec (input left right : α → List Symbol) (a : α) (size : ℕ)
    (hi : (input a).length ≤ size) (hl : (left a).length ≤ size)
    (hr : (right a).length ≤ size) :
    Executes (contract input left right) size program
      (ioStore (0 : Port) (false,Symbol.zero) (input a))
      (ioStore (0 : Port) (false,Symbol.zero) (left a ++ right a))
      (9 * (input a).length + 12 * (left a).length +
        8 * (left a ++ right a).length + 19) := by
  let R := contract input left right
  have hd := LaxCallIndexMap.map_exec (fun _ : Unit => false)
    (fun _ : Unit => R false) R (fun _ _ _ h => h)
    (LaxExactLPQueryDuplicateTM2.program_exec (R := fun _ : Unit => R false)
      size (input a))
  have hc0 : Executes R size (.call false (0 : Port))
      (store (input a) (input a) [] false .zero)
      (store (left a) (input a) [] false .zero) 1 := by
    have hCall := Executes.call (R := R) (σ := Control) false (0 : Port)
      (store (input a) (input a) [] false .zero) (left a)
      (by exact ⟨a,rfl,rfl⟩) (by simpa [store] using hi) hl
    have hState :
        (⟨(store (input a) (input a) [] false .zero).state, Function.update
          (store (input a) (input a) [] false .zero).stk 0 (left a)⟩ : CopyStore)=
        store (left a) (input a) [] false .zero := by
      apply congrArg (fun stk : Port→List Symbol=>
        (⟨(false,Symbol.zero),stk⟩ : CopyStore))
      funext k
      fin_cases k <;> simp [store,Function.update]
    simpa only [hState] using hCall
  have hc1 : Executes R size (.call true (1 : Port))
      (store (left a) (input a) [] false .zero)
      (store (left a) (right a) [] false .zero) 1 := by
    have hCall := Executes.call (R := R) (σ := Control) true (1 : Port)
      (store (left a) (input a) [] false .zero) (right a)
      (by exact ⟨a,rfl,rfl⟩) (by simpa [store] using hi) hr
    have hState :
        (⟨(store (left a) (input a) [] false .zero).state, Function.update
          (store (left a) (input a) [] false .zero).stk 1 (right a)⟩ : CopyStore)=
        store (left a) (right a) [] false .zero := by
      apply congrArg (fun stk : Port→List Symbol=>
        (⟨(false,Symbol.zero),stk⟩ : CopyStore))
      funext k
      fin_cases k <;> simp [store,Function.update]
    simpa only [hState] using hCall
  have hp := LaxCallIndexMap.map_exec (fun _ : Unit => false)
    (fun _ : Unit => R false) R (fun _ _ _ h => h)
    (LaxExactLPQueryDuplicateTM2.program_exec_prefix
      (R := fun _ : Unit => R false) size (left a) (right a))
  have hcommit := LaxNoCallProgramLift.lift_exec R
    (FairDivision.FE.SpernerPersistentStateCommitTM2.program_exec
      (left a) (left a ++ right a)) (targetSize := size)
  have hStart : ioStore (0 : Port) (false,Symbol.zero) (input a)=
      store (input a) [] [] false .zero := by
    apply congrArg (fun stk : Port→List Symbol=>
      (⟨(false,Symbol.zero),stk⟩ : CopyStore))
    funext k
    fin_cases k <;> simp [ioStore,store,Function.update]
  have hFinish : store (left a++right a) [] [] false .zero=
      ioStore (0 : Port) (false,Symbol.zero) (left a++right a) := by
    apply congrArg (fun stk : Port→List Symbol=>
      (⟨(false,Symbol.zero),stk⟩ : CopyStore))
    funext k
    fin_cases k <;> simp [ioStore,store,Function.update]
  rw [hStart,← hFinish]
  have hTrace := Executes.seq hd
    (Executes.seq hc0 (Executes.seq hc1 (Executes.seq hp hcommit)))
  have hCost : (9*(input a).length+5)+
      (1+(1+((9*(left a).length+5)+
        (3*(left a).length+8*(left a++right a).length+7))))=
      9*(input a).length+12*(left a).length+
        8*(left a++right a).length+19 := by omega
  rw [hCost] at hTrace
  simpa only [program] using hTrace

/-- No parser/totality hypotheses are imposed on either actual subroutine. -/
theorem finitePolytime_symbols (input left right : α → List Symbol)
    (hl : FinitePolytime input (id : List Symbol → List Symbol) left)
    (hr : FinitePolytime input (id : List Symbol → List Symbol) right) :
    FinitePolytime input (id : List Symbol → List Symbol) (fun a => left a ++ right a) := by
  obtain ⟨pl,hpl⟩ := Lax218471Proofs.Combinators.output_size hl.toPolytime
  obtain ⟨pr,hpr⟩ := Lax218471Proofs.Combinators.output_size hr.toPolytime
  let cap := X + pl + pr
  let steps := C 9 * X + C 12 * pl + C 8 * (pl + pr) + C 19
  have hlib : ∀ b, Nonempty (FiniteImplementation (contract input left right b)) := by
    intro b
    cases b
    · simpa [contract] using hl.graph_realizable
    · simpa [contract] using hr.graph_realizable
  apply LaxFiniteSubstitution.polytime (contract input left right) hlib program
    (0 : Port) (0 : Port) (false,Symbol.zero) input id
    (fun a => left a ++ right a) steps cap
  intro a
  have hl' : (left a).length≤pl.eval (input a).length := by
    simpa only [id_eq] using hpl a
  have hr' : (right a).length≤pr.eval (input a).length := by
    simpa only [id_eq] using hpr a
  have hInputSize : (input a).length≤cap.eval (input a).length := by
    simp only [cap,eval_add,eval_X]
    omega
  have hLeftSize : (left a).length≤cap.eval (input a).length := by
    simp only [cap,eval_add,eval_X]
    omega
  have hRightSize : (right a).length≤cap.eval (input a).length := by
    simp only [cap,eval_add,eval_X]
    omega
  refine ⟨9 * (input a).length + 12 * (left a).length +
    8 * (left a ++ right a).length + 19,?_,?_⟩
  · simp only [steps,eval_add,eval_mul,eval_C,eval_X,List.length_append]
    omega
  · exact program_exec input left right a _ hInputSize hLeftSize hRightSize

theorem finitePolytime_words (input left right : α → List ℕ)
    (hl : FinitePolytime (fun a => encode (input a)) encode left)
    (hr : FinitePolytime (fun a => encode (input a)) encode right) :
    FinitePolytime (fun a => encode (input a)) encode (fun a => left a ++ right a) := by
  have hl' : FinitePolytime (fun a => encode (input a)) id (fun a => encode (left a)) :=
    PolytimeDomainTransport.finiteChangeOutput hl (fun _ => rfl)
  have hr' : FinitePolytime (fun a => encode (input a)) id (fun a => encode (right a)) :=
    PolytimeDomainTransport.finiteChangeOutput hr (fun _ => rfl)
  exact PolytimeDomainTransport.finiteChangeOutput
    (finitePolytime_symbols _ _ _ hl' hr') (by intro a; simp [encode,List.flatMap_append])

end FairDivision.Optimization.TypedParallelCall
