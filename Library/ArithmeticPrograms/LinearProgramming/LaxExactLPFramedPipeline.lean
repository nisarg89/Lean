import ArithmeticPrograms.Machines.LaxFiniteSubstitution
import ArithmeticPrograms.LinearProgramming.Machines.LaxExactLPQueryDuplicateTM2
import ArithmeticPrograms.LinearProgramming.LaxCallIndexMap
import ArithmeticPrograms.LinearProgramming.LaxNoCallProgramLift
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerPersistentStateCommitTM2
import Lax218471Proofs.Combinators
import Lax218471Proofs.PolynomialBounds
import Mathlib.Tactic

/-!
# Exact LP composition with a self-parsing word-list prefix

The first fixed three-port copier puts the original binary query on
both ports 0 and 1. A total preprocessor replaces port 1 with LP input;
the published exact solver replaces it with its certificate. A second
run of the same copier prefixes the original binary query to the reply.
Because `encode (xs ++ ys) = encode xs ++ encode ys`, the result is one
ordinary encoded word list. The FE query header determines its exact
prefix length, so the parser can split the two lists without an extra
binary delimiter. Finally, the existing finite-state commit routine
replaces the retained query by the parser's output and clears the other
ports.

The two FE-specific functions enter as ordinary `Polytime` subroutines.
All routing and resource composition are proved by fixed finite-state
source code. This module is
-/

set_option autoImplicit false

namespace FairDivision.Optimization.LaxExactLPFramedPipeline

open Lax759944.BinaryWordEncoding
open Lax218471.Programs Lax218471.Subroutine
open Lax218471.Substitution Lax218471.PolynomialTime Polynomial
open FairDivision.FE.SpernerPersistentStackCopyTM2
open FairDivision.Optimization.LaxExactLPCallTM2
open FairDivision.Optimization.LaxExactLPQueryDuplicateTM2

def contract (prepare parse : List ℕ → List ℕ)
    (i : Fin 3) : List Symbol → List Symbol → Prop :=
  if i = 0 then Graph encode encode prepare
  else if i = 1 then solverContract ()
  else Graph encode encode parse

theorem contract_library
    (prepare parse : List ℕ → List ℕ)
    (hprepare : Polytime encode encode prepare)
    (hparse : Polytime encode encode parse) :
    ∀ i, Nonempty (Implementation (contract prepare parse i)) := by
  intro i
  fin_cases i
  · simpa [contract] using
      (Lax218471Proofs.Combinators.graph_realizable hprepare)
  · simpa [contract] using solverLibrary ()
  · simpa [contract] using
      (Lax218471Proofs.Combinators.graph_realizable hparse)

noncomputable def framedWords (words : List ℕ) (prepare : List ℕ → List ℕ) :
    List ℕ :=
  words ++ Lax109476Proofs.RamUniformSolver.solve (prepare words)

noncomputable def framedReply (words : List ℕ) (prepare : List ℕ → List ℕ) :
    List Symbol := encode (framedWords words prepare)

noncomputable def result (prepare parse : List ℕ → List ℕ)
    (words : List ℕ) : List ℕ :=
  parse (framedWords words prepare)

private theorem call_port1_exec
    (R : Fin 3 → List Symbol → List Symbol → Prop)
    (i : Fin 3) (metadata input output : List Symbol) (size : ℕ)
    (hgraph : R i input output)
    (hinput : input.length ≤ size)
    (houtput : output.length ≤ size) :
    Executes R size (.call i (1 : Port))
      (store metadata input [] false .zero)
      (store metadata output [] false .zero) 1 := by
  have hcall := Executes.call (R := R) (σ := Control)
    i (1 : Port) (store metadata input [] false .zero)
    output hgraph (by simpa [store] using hinput) houtput
  have hstore :
      (⟨(store metadata input [] false .zero).state,
        Function.update (store metadata input [] false .zero).stk 1
          output⟩ : CopyStore) =
        store metadata output [] false .zero := by
    apply congrArg (fun stk : Port → List Symbol =>
      (⟨(false, Symbol.zero),stk⟩ : CopyStore))
    funext k
    fin_cases k <;> simp [store, Function.update]
  rw [hstore] at hcall
  exact hcall

private def copyIntoLibrary : Program Port Symbol Control (Fin 3) :=
  LaxCallIndexMap.map (fun _ : Unit => (1 : Fin 3))
    LaxExactLPQueryDuplicateTM2.program

private theorem copyIntoLibrary_exec
    (prepare parse : List ℕ → List ℕ)
    (size : ℕ) (query payload : List Symbol) :
    Executes (contract prepare parse) size copyIntoLibrary
      (store query payload [] false .zero)
      (store query (query ++ payload) [] false .zero)
      (9 * query.length + 5) := by
  exact LaxCallIndexMap.map_exec
    (fun _ : Unit => (1 : Fin 3))
    solverContract (contract prepare parse)
    (fun i xs ys hi => by
      cases i
      simpa [contract] using hi)
    (LaxExactLPQueryDuplicateTM2.program_exec_prefix size query payload)

def wrapper : Program Port Symbol Control (Fin 3) :=
  .seq copyIntoLibrary
    (.seq (.call 0 1)
      (.seq (.call 1 1)
        (.seq copyIntoLibrary
          (.seq (.call 2 1)
            (LaxNoCallProgramLift.lift
              FairDivision.FE.SpernerPersistentStateCommitTM2.program)))))

/-- Exact source execution and cost for every input word list. -/
theorem wrapper_exec
    (prepare parse : List ℕ → List ℕ)
    (words : List ℕ) (size : ℕ)
    (hinput : (encode words).length ≤ size)
    (hprepared : (encode (prepare words)).length ≤ size)
    (hreply : (encode
      (Lax109476Proofs.RamUniformSolver.solve (prepare words))).length ≤ size)
    (hframed : (framedReply words prepare).length ≤ size)
    (hparsed : (encode (result prepare parse words)).length ≤ size) :
    Executes (contract prepare parse) size wrapper
      (ioStore (0 : Port) (false, Symbol.zero) (encode words))
      (ioStore (0 : Port) (false, Symbol.zero)
        (encode (result prepare parse words)))
      (21 * (encode words).length +
        8 * (encode (result prepare parse words)).length + 20) := by
  let q := encode words
  let w := encode (prepare words)
  let y := encode
    (Lax109476Proofs.RamUniformSolver.solve (prepare words))
  let frame := framedReply words prepare
  let z := encode (result prepare parse words)
  have hstart :
      ioStore (0 : Port) (false, Symbol.zero) q =
        store q [] [] false .zero := by
    apply congrArg (fun stk : Port → List Symbol =>
      (⟨(false, Symbol.zero),stk⟩ : CopyStore))
    funext k
    fin_cases k <;> simp [ioStore, store, Function.update]
  have hfinish :
      store z [] [] false .zero =
        ioStore (0 : Port) (false, Symbol.zero) z := by
    apply congrArg (fun stk : Port → List Symbol =>
      (⟨(false, Symbol.zero),stk⟩ : CopyStore))
    funext k
    fin_cases k <;> simp [ioStore, store, Function.update]
  have hframe : frame = q ++ y := by
    simp [frame, framedReply, framedWords, q, y,
      encode, List.flatMap_append]
  have hcopy : Executes (contract prepare parse) size
      copyIntoLibrary
      (store q [] [] false .zero)
      (store q q [] false .zero)
      (9 * q.length + 5) := by
    simpa using copyIntoLibrary_exec prepare parse size q []
  have hprepCall : Executes (contract prepare parse) size
      (.call (0 : Fin 3) (1 : Port))
      (store q q [] false .zero)
      (store q w [] false .zero) 1 := by
    apply call_port1_exec
    · exact ⟨words, rfl, rfl⟩
    · exact hinput
    · exact hprepared
  have hsolverCall : Executes (contract prepare parse) size
      (.call (1 : Fin 3) (1 : Port))
      (store q w [] false .zero)
      (store q y [] false .zero) 1 := by
    apply call_port1_exec
    · exact ⟨prepare words, rfl, rfl⟩
    · exact hprepared
    · exact hreply
  have hprefix : Executes (contract prepare parse) size
      copyIntoLibrary
      (store q y [] false .zero)
      (store q frame [] false .zero)
      (9 * q.length + 5) := by
    rw [hframe]
    exact copyIntoLibrary_exec prepare parse size q y
  have hparseCall : Executes (contract prepare parse) size
      (.call (2 : Fin 3) (1 : Port))
      (store q frame [] false .zero)
      (store q z [] false .zero) 1 := by
    apply call_port1_exec
    · exact ⟨framedWords words prepare, rfl, rfl⟩
    · exact hframed
    · exact hparsed
  have hcommit : Executes (contract prepare parse) size
      (LaxNoCallProgramLift.lift
        FairDivision.FE.SpernerPersistentStateCommitTM2.program)
      (store q z [] false .zero)
      (store z [] [] false .zero)
      (3 * q.length + 8 * z.length + 7) := by
    exact LaxNoCallProgramLift.lift_exec (contract prepare parse)
      (FairDivision.FE.SpernerPersistentStateCommitTM2.program_exec q z)
      (targetSize := size)
  have hseq := Executes.seq hcopy
    (Executes.seq hprepCall
      (Executes.seq hsolverCall
        (Executes.seq hprefix
          (Executes.seq hparseCall hcommit))))
  have hCost : (9*q.length+5)+(1+(1+((9*q.length+5)+
      (1+(3*q.length+8*z.length+7)))))=21*q.length+8*z.length+20 := by omega
  rw [hCost] at hseq
  rw [hstart, ← hfinish]
  simpa only [wrapper,q,z] using hseq

theorem polytime_of_resource_bounds
    (prepare parse : List ℕ → List ℕ)
    (hprepare : Polytime encode encode prepare)
    (hparse : Polytime encode encode parse)
    (steps stackSize : Polynomial ℕ)
    (hresources : ∀ words : List ℕ,
      (encode words).length ≤ stackSize.eval (encode words).length ∧
      (encode (prepare words)).length ≤
        stackSize.eval (encode words).length ∧
      (encode (Lax109476Proofs.RamUniformSolver.solve
        (prepare words))).length ≤ stackSize.eval (encode words).length ∧
      (framedReply words prepare).length ≤
        stackSize.eval (encode words).length ∧
      (encode (result prepare parse words)).length ≤
        stackSize.eval (encode words).length ∧
      21 * (encode words).length +
        8 * (encode (result prepare parse words)).length + 20 ≤
          steps.eval (encode words).length) :
    Polytime encode encode (result prepare parse) := by
  apply Lax218471Proofs.Substitution.polytime
    (contract prepare parse)
    (contract_library prepare parse hprepare hparse)
    wrapper (0 : Port) (0 : Port) (false, Symbol.zero)
    encode encode (result prepare parse) steps stackSize
  intro words
  rcases hresources words with ⟨h₀, h₁, h₂, h₃, h₄, hsteps⟩
  exact ⟨21 * (encode words).length +
      8 * (encode (result prepare parse words)).length + 20,
    hsteps,
    wrapper_exec prepare parse words
      (stackSize.eval (encode words).length)
      h₀ h₁ h₂ h₃ h₄⟩

/-- The wrapper's stack and instruction polynomials are supplied
automatically by the output-size theorems for its three subroutines. -/
theorem polytime_of_prepare_and_framed_parse
    (prepare parse : List ℕ → List ℕ)
    (hprepare : Polytime encode encode prepare)
    (hparse : Polytime encode encode parse) :
    Polytime encode encode (result prepare parse) := by
  obtain ⟨prepP, hprepSize⟩ :=
    Lax218471Proofs.Combinators.output_size hprepare
  obtain ⟨solverP, hsolverSize⟩ := solver_output_bitSize_poly
  obtain ⟨parseP, hparseSize⟩ :=
    Lax218471Proofs.Combinators.output_size hparse
  let replyP : Polynomial ℕ := solverP.comp prepP
  let frameP : Polynomial ℕ := X + replyP
  let parsedP : Polynomial ℕ := parseP.comp frameP
  let stackP : Polynomial ℕ :=
    X + prepP + replyP + frameP + parsedP
  let stepsP : Polynomial ℕ :=
    C 21 * X + C 8 * parsedP + C 20
  apply polytime_of_resource_bounds prepare parse hprepare hparse
    stepsP stackP
  intro words
  let L := (encode words).length
  have hprepBound : (encode (prepare words)).length ≤ prepP.eval L :=
    hprepSize words
  have hreplyBound :
      (encode (Lax109476Proofs.RamUniformSolver.solve
        (prepare words))).length ≤ replyP.eval L := by
    have hs := hsolverSize (prepare words)
    have hm := Lax218471Proofs.PolynomialBounds.eval_mono solverP hprepBound
    simpa only [bitSize, replyP, eval_comp] using hs.trans hm
  have hframeLength : (framedReply words prepare).length =
      L +
        (encode (Lax109476Proofs.RamUniformSolver.solve
          (prepare words))).length := by
    simp [framedReply, framedWords, encode, L,
      List.flatMap_append]
  have hframeBound :
      (framedReply words prepare).length ≤ frameP.eval L := by
    rw [hframeLength]
    simp only [frameP, eval_add, eval_X]
    omega
  have hparsedBound :
      (encode (result prepare parse words)).length ≤
        parsedP.eval L := by
    have hp := hparseSize (framedWords words prepare)
    have hm := Lax218471Proofs.PolynomialBounds.eval_mono parseP hframeBound
    exact hp.trans (by simpa only [parsedP, eval_comp, framedReply] using hm)
  have hstack₀ : L ≤ stackP.eval L := by
    simp only [stackP, eval_add, eval_X]
    omega
  have hstack₁ : (encode (prepare words)).length ≤
      stackP.eval L := by
    simp only [stackP, eval_add, eval_X]
    omega
  have hstack₂ :
      (encode (Lax109476Proofs.RamUniformSolver.solve
        (prepare words))).length ≤ stackP.eval L := by
    simp only [stackP, eval_add, eval_X]
    omega
  have hstack₃ : (framedReply words prepare).length ≤
      stackP.eval L := by
    simp only [stackP, eval_add, eval_X]
    omega
  have hstack₄ : (encode (result prepare parse words)).length ≤
      stackP.eval L := by
    simp only [stackP, eval_add, eval_X]
    omega
  have hsteps :
      21 * L + 8 * (encode (result prepare parse words)).length + 20 ≤
        stepsP.eval L := by
    simp only [stepsP, eval_add, eval_mul, eval_C, eval_X]
    omega
  exact ⟨hstack₀, hstack₁, hstack₂, hstack₃,
    hstack₄, hsteps⟩


/-- Finite working alphabet versions of the same charged wrapper. -/
theorem contract_finiteLibrary
    (prepare parse : List ℕ → List ℕ)
    (hprepare : FairDivision.Optimization.FiniteTM2.FinitePolytime encode encode prepare)
    (hparse : FairDivision.Optimization.FiniteTM2.FinitePolytime encode encode parse) :
    ∀ i, Nonempty (FairDivision.Optimization.FiniteTM2.FiniteImplementation (contract prepare parse i)) := by
  intro i
  fin_cases i
  · simpa [contract] using
      hprepare.graph_realizable
  · simpa [contract] using solverFiniteLibrary ()
  · simpa [contract] using
      hparse.graph_realizable

theorem finitePolytime_of_resource_bounds
    (prepare parse : List ℕ → List ℕ)
    (hprepare : FairDivision.Optimization.FiniteTM2.FinitePolytime encode encode prepare)
    (hparse : FairDivision.Optimization.FiniteTM2.FinitePolytime encode encode parse)
    (steps stackSize : Polynomial ℕ)
    (hresources : ∀ words : List ℕ,
      (encode words).length ≤ stackSize.eval (encode words).length ∧
      (encode (prepare words)).length ≤
        stackSize.eval (encode words).length ∧
      (encode (Lax109476Proofs.RamUniformSolver.solve
        (prepare words))).length ≤ stackSize.eval (encode words).length ∧
      (framedReply words prepare).length ≤
        stackSize.eval (encode words).length ∧
      (encode (result prepare parse words)).length ≤
        stackSize.eval (encode words).length ∧
      21 * (encode words).length +
        8 * (encode (result prepare parse words)).length + 20 ≤
          steps.eval (encode words).length) :
    FairDivision.Optimization.FiniteTM2.FinitePolytime encode encode (result prepare parse) := by
  apply FairDivision.Optimization.LaxFiniteSubstitution.polytime
    (contract prepare parse)
    (contract_finiteLibrary prepare parse hprepare hparse)
    wrapper (0 : Port) (0 : Port) (false, Symbol.zero)
    encode encode (result prepare parse) steps stackSize
  intro words
  rcases hresources words with ⟨h₀, h₁, h₂, h₃, h₄, hsteps⟩
  exact ⟨21 * (encode words).length +
      8 * (encode (result prepare parse words)).length + 20,
    hsteps,
    wrapper_exec prepare parse words
      (stackSize.eval (encode words).length)
      h₀ h₁ h₂ h₃ h₄⟩

theorem finitePolytime_of_prepare_and_framed_parse
    (prepare parse : List ℕ → List ℕ)
    (hprepare : FairDivision.Optimization.FiniteTM2.FinitePolytime encode encode prepare)
    (hparse : FairDivision.Optimization.FiniteTM2.FinitePolytime encode encode parse) :
    FairDivision.Optimization.FiniteTM2.FinitePolytime encode encode (result prepare parse) := by
  obtain ⟨prepP, hprepSize⟩ :=
    Lax218471Proofs.Combinators.output_size hprepare.toPolytime
  obtain ⟨solverP, hsolverSize⟩ := solver_output_bitSize_poly
  obtain ⟨parseP, hparseSize⟩ :=
    Lax218471Proofs.Combinators.output_size hparse.toPolytime
  let replyP : Polynomial ℕ := solverP.comp prepP
  let frameP : Polynomial ℕ := X + replyP
  let parsedP : Polynomial ℕ := parseP.comp frameP
  let stackP : Polynomial ℕ :=
    X + prepP + replyP + frameP + parsedP
  let stepsP : Polynomial ℕ :=
    C 21 * X + C 8 * parsedP + C 20
  apply finitePolytime_of_resource_bounds prepare parse hprepare hparse
    stepsP stackP
  intro words
  let L := (encode words).length
  have hprepBound : (encode (prepare words)).length ≤ prepP.eval L :=
    hprepSize words
  have hreplyBound :
      (encode (Lax109476Proofs.RamUniformSolver.solve
        (prepare words))).length ≤ replyP.eval L := by
    have hs := hsolverSize (prepare words)
    have hm := Lax218471Proofs.PolynomialBounds.eval_mono solverP hprepBound
    simpa only [bitSize, replyP, eval_comp] using hs.trans hm
  have hframeLength : (framedReply words prepare).length =
      L +
        (encode (Lax109476Proofs.RamUniformSolver.solve
          (prepare words))).length := by
    simp [framedReply, framedWords, encode, L,
      List.flatMap_append]
  have hframeBound :
      (framedReply words prepare).length ≤ frameP.eval L := by
    rw [hframeLength]
    simp only [frameP, eval_add, eval_X]
    omega
  have hparsedBound :
      (encode (result prepare parse words)).length ≤
        parsedP.eval L := by
    have hp := hparseSize (framedWords words prepare)
    have hm := Lax218471Proofs.PolynomialBounds.eval_mono parseP hframeBound
    exact hp.trans (by simpa only [parsedP, eval_comp, framedReply] using hm)
  have hstack₀ : L ≤ stackP.eval L := by
    simp only [stackP, eval_add, eval_X]
    omega
  have hstack₁ : (encode (prepare words)).length ≤
      stackP.eval L := by
    simp only [stackP, eval_add, eval_X]
    omega
  have hstack₂ :
      (encode (Lax109476Proofs.RamUniformSolver.solve
        (prepare words))).length ≤ stackP.eval L := by
    simp only [stackP, eval_add, eval_X]
    omega
  have hstack₃ : (framedReply words prepare).length ≤
      stackP.eval L := by
    simp only [stackP, eval_add, eval_X]
    omega
  have hstack₄ : (encode (result prepare parse words)).length ≤
      stackP.eval L := by
    simp only [stackP, eval_add, eval_X]
    omega
  have hsteps :
      21 * L + 8 * (encode (result prepare parse words)).length + 20 ≤
        stepsP.eval L := by
    simp only [stepsP, eval_add, eval_mul, eval_C, eval_X]
    omega
  exact ⟨hstack₀, hstack₁, hstack₂, hstack₃,
    hstack₄, hsteps⟩

end FairDivision.Optimization.LaxExactLPFramedPipeline
