import ArithmeticPrograms.LinearProgramming.LaxExactLPFramedPipeline
import FairDivision.Computation.Optimization.Convexity.PolytimeDomainTransport
import Lax218471Proofs.Combinators
import Mathlib.Tactic

/-!
# A typed exact-LP call retaining its original input

A preparation computer produces the actual rational LP request. The
published solver replaces its call port with an exact certificate. A
parser receives the original input followed by that reply. This adapter
uses the existing three-port copy/call/commit program and the existing
finite subroutine compiler. Its contracts can be restricted to the
canonical input domain; no behavior on malformed records is required.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.TypedExactLPCall

open Lax759944.BinaryWordEncoding
open Lax218471.Programs Lax218471.Subroutine Lax218471.PolynomialTime
open Lax218471.Substitution
open FairDivision.Optimization.FiniteTM2
open FairDivision.Optimization.LaxExactLPCallTM2
open FairDivision.Optimization.LaxExactLPQueryDuplicateTM2
open FairDivision.FE.SpernerPersistentStackCopyTM2
open Polynomial

variable {α : Type}

noncomputable def frame (input prepare : α → List ℕ) (a : α) : List ℕ :=
  input a ++ Lax109476Proofs.RamUniformSolver.solve (prepare a)

def contract (input prepare output : α → List ℕ)
    (i : Fin 3) : List Symbol → List Symbol → Prop :=
  if i = 0 then Graph (fun a => encode (input a)) encode prepare
  else if i = 1 then solverContract ()
  else Graph (fun a => encode (frame input prepare a)) encode output

private theorem call_port1_exec
    (R : Fin 3 → List Symbol → List Symbol → Prop)
    (i : Fin 3) (metadata input output : List Symbol) (size : ℕ)
    (hgraph : R i input output)
    (hinput : input.length ≤ size) (houtput : output.length ≤ size) :
    Executes R size (.call i (1 : Port))
      (store metadata input [] false .zero)
      (store metadata output [] false .zero) 1 := by
  have hcall := Executes.call (R := R) (σ := Control)
    i (1 : Port) (store metadata input [] false .zero)
    output hgraph (by simpa [store] using hinput) houtput
  have hstore :
      (⟨(store metadata input [] false .zero).state, Function.update
        (store metadata input [] false .zero).stk 1 output⟩ : CopyStore) =
      store metadata output [] false .zero := by
    apply congrArg (fun stk : Port→List Symbol=>
      (⟨(false,Symbol.zero),stk⟩ : CopyStore))
    funext k
    fin_cases k <;> simp [store,Function.update]
  rw [hstore] at hcall
  exact hcall

private def copyIntoLibrary : Program Port Symbol Control (Fin 3) :=
  LaxCallIndexMap.map (fun _ : Unit => (1 : Fin 3))
    LaxExactLPQueryDuplicateTM2.program

private theorem copy_exec (input prepare output : α → List ℕ)
    (size : ℕ) (query payload : List Symbol) :
    Executes (contract input prepare output) size copyIntoLibrary
      (store query payload [] false .zero)
      (store query (query ++ payload) [] false .zero)
      (9 * query.length + 5) := by
  exact LaxCallIndexMap.map_exec
    (fun _ : Unit => (1 : Fin 3)) solverContract
    (contract input prepare output)
    (fun i xs ys hi => by cases i; simpa [contract] using hi)
    (LaxExactLPQueryDuplicateTM2.program_exec_prefix size query payload)

/-- This is the shared generic three-port wrapper, with only its
subroutine contracts specialized to a typed canonical domain. -/
def program : Program Port Symbol Control (Fin 3) :=
  .seq copyIntoLibrary
    (.seq (.call 0 1)
      (.seq (.call 1 1)
        (.seq copyIntoLibrary
          (.seq (.call 2 1)
            (LaxNoCallProgramLift.lift
              FairDivision.FE.SpernerPersistentStateCommitTM2.program)))))

theorem program_eq_generic : program = LaxExactLPFramedPipeline.wrapper := rfl

/-- An exact execution uses precisely the supplied preparation, actual
solver reply and canonical parser output. -/
theorem program_exec (input prepare output : α → List ℕ)
    (a : α) (size : ℕ)
    (hinput : (encode (input a)).length ≤ size)
    (hprepared : (encode (prepare a)).length ≤ size)
    (hreply : (encode (Lax109476Proofs.RamUniformSolver.solve (prepare a))).length ≤ size)
    (hframe : (encode (frame input prepare a)).length ≤ size)
    (houtput : (encode (output a)).length ≤ size) :
    Executes (contract input prepare output) size program
      (ioStore (0 : Port) (false, Symbol.zero) (encode (input a)))
      (ioStore (0 : Port) (false, Symbol.zero) (encode (output a)))
      (21 * (encode (input a)).length + 8 * (encode (output a)).length + 20) := by
  let q := encode (input a)
  let w := encode (prepare a)
  let y := encode (Lax109476Proofs.RamUniformSolver.solve (prepare a))
  let z := encode (output a)
  have hFrame : encode (frame input prepare a) = q ++ y := by
    simp [frame, q, y, encode, List.flatMap_append]
  have hStart : ioStore (0 : Port) (false, Symbol.zero) q =
      store q [] [] false .zero := by
    apply congrArg (fun stk : Port→List Symbol=>
      (⟨(false,Symbol.zero),stk⟩ : CopyStore))
    funext k
    fin_cases k <;> simp [ioStore,store,Function.update]
  have hFinish : store z [] [] false .zero =
      ioStore (0 : Port) (false, Symbol.zero) z := by
    apply congrArg (fun stk : Port→List Symbol=>
      (⟨(false,Symbol.zero),stk⟩ : CopyStore))
    funext k
    fin_cases k <;> simp [ioStore,store,Function.update]
  have hCopy : Executes (contract input prepare output) size copyIntoLibrary
      (store q [] [] false .zero) (store q q [] false .zero) (9*q.length+5) := by
    simpa only [List.append_nil] using copy_exec input prepare output size q []
  have hPrepare : Executes (contract input prepare output) size
      (.call 0 (1 : Port)) (store q q [] false .zero)
      (store q w [] false .zero) 1 :=
    call_port1_exec _ _ _ _ _ _ ⟨a, rfl, rfl⟩ hinput hprepared
  have hSolve : Executes (contract input prepare output) size
      (.call 1 (1 : Port)) (store q w [] false .zero)
      (store q y [] false .zero) 1 :=
    call_port1_exec _ _ _ _ _ _ ⟨prepare a, rfl, rfl⟩ hprepared hreply
  have hPrefix := copy_exec input prepare output size q y
  have hParse : Executes (contract input prepare output) size
      (.call 2 (1 : Port)) (store q (q ++ y) [] false .zero)
      (store q z [] false .zero) 1 := by
    apply call_port1_exec
    · exact ⟨a, hFrame, rfl⟩
    · simpa only [hFrame] using hframe
    · exact houtput
  have hCommit : Executes (contract input prepare output) size
      (LaxNoCallProgramLift.lift FairDivision.FE.SpernerPersistentStateCommitTM2.program)
      (store q z [] false .zero) (store z [] [] false .zero)
      (3 * q.length + 8 * z.length + 7) :=
    LaxNoCallProgramLift.lift_exec (contract input prepare output)
      (FairDivision.FE.SpernerPersistentStateCommitTM2.program_exec q z)
      (targetSize := size)
  rw [hStart, ← hFinish]
  have hTrace := Executes.seq hCopy
    (Executes.seq hPrepare (Executes.seq hSolve
      (Executes.seq hPrefix (Executes.seq hParse hCommit))))
  have hCost : (9*q.length+5)+(1+(1+((9*q.length+5)+
        (1+(3*q.length+8*z.length+7)))))=21*q.length+8*z.length+20 := by omega
  rw [hCost] at hTrace
  simpa only [program,q,z] using hTrace

/-- Finite working alphabets survive this context-preserving call.
The two application premises are concrete preparation and reply-parser
computers; the exact LP solver is the published implementation. -/
theorem finitePolytime (input prepare output : α → List ℕ)
    (hPrepare : FinitePolytime (fun a => encode (input a)) encode prepare)
    (hParse : FinitePolytime (fun a => encode (frame input prepare a)) encode output) :
    FinitePolytime (fun a => encode (input a)) encode output := by
  have hLibrary : ∀ i, Nonempty
      (FiniteImplementation (contract input prepare output i)) := by
    intro i
    fin_cases i
    · simpa [contract] using hPrepare.graph_realizable
    · simpa [contract] using solverFiniteLibrary ()
    · simpa [contract] using hParse.graph_realizable
  obtain ⟨p, hp⟩ := Lax218471Proofs.Combinators.output_size hPrepare.toPolytime
  obtain ⟨s, hs⟩ := solver_output_bitSize_poly
  obtain ⟨t, ht⟩ := Lax218471Proofs.Combinators.output_size hParse.toPolytime
  let replyP := s.comp p
  let frameP := X + replyP
  let outputP := t.comp frameP
  let stackP := X + p + replyP + frameP + outputP
  let stepsP := 21 * X + 8 * outputP + 20
  apply LaxFiniteSubstitution.polytime (contract input prepare output) hLibrary
    program (0 : Port) (0 : Port) (false, Symbol.zero)
    (fun a => encode (input a)) encode output stepsP stackP
  intro a
  let L := (encode (input a)).length
  have hPrep : (encode (prepare a)).length ≤ p.eval L := hp a
  have hReply : (encode (Lax109476Proofs.RamUniformSolver.solve (prepare a))).length ≤
      replyP.eval L := by
    exact (hs (prepare a)).trans
      (by simpa only [replyP, eval_comp, bitSize] using
        Lax218471Proofs.PolynomialBounds.eval_mono s hPrep)
  have hFrameLength : (encode (frame input prepare a)).length =
      L + (encode (Lax109476Proofs.RamUniformSolver.solve (prepare a))).length := by
    simp [frame, encode, List.flatMap_append, L]
  have hFrame : (encode (frame input prepare a)).length ≤ frameP.eval L := by
    rw [hFrameLength]
    simp only [frameP, eval_add, eval_X]
    omega
  have hOutput : (encode (output a)).length ≤ outputP.eval L := by
    exact (ht a).trans
      (by simpa only [outputP, eval_comp] using
        Lax218471Proofs.PolynomialBounds.eval_mono t hFrame)
  have hBounds : L ≤ stackP.eval L ∧
      (encode (prepare a)).length ≤ stackP.eval L ∧
      (encode (Lax109476Proofs.RamUniformSolver.solve (prepare a))).length ≤ stackP.eval L ∧
      (encode (frame input prepare a)).length ≤ stackP.eval L ∧
      (encode (output a)).length ≤ stackP.eval L := by
    simp only [stackP, eval_add, eval_X]
    omega
  refine ⟨21 * L + 8 * (encode (output a)).length + 20, ?_, ?_⟩
  · change 21*L+8*(encode (output a)).length+20≤stepsP.eval L
    simp only [stepsP,eval_add,eval_mul,eval_ofNat,eval_X]
    omega
  · exact program_exec input prepare output a _
      hBounds.1 hBounds.2.1 hBounds.2.2.1 hBounds.2.2.2.1 hBounds.2.2.2.2

end FairDivision.Optimization.TypedExactLPCall
