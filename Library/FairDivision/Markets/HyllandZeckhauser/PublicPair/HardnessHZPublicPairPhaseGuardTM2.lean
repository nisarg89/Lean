import ArithmeticPrograms.Machines.FiniteTM2Polytime
import ArithmeticPrograms.Machines.LaxFiniteSubstitution
import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZPublicPairPhaseGuardExecution
import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZPublicPairDimensionGraphCall
import Lax218471Proofs.Substitution
import Mathlib.Tactic

/-! Fixed finite TM2 for the phase-aware two-sentinel pass.
 -/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZPublicPairPhaseGuardTM2

open Lax759944.BinaryWordEncoding
open Lax218471.Subroutine
open Lax218471.Programs
open Lax218471.PolynomialTime
open Lax218471.Substitution
open Lax218471Proofs.Substitution
open LiteralBitEmitterRAM
open HZBooleanPairProductProgram
open HZBooleanPairSymbolDelimiter
open HZPublicPairDimensionGuardCodec
open HZPublicPairPhaseGuardProgram
open HZPublicPairDimensionGraphCall
open Polynomial

structure Job where
  source : List Bool
  graph : List Bool
  answer : List Bool
  n : ℕ
  N : ℕ

def inputSymbols (j : Job) : List Symbol :=
  tripleSymbols j.source
    (j.n :: j.N :: 0 :: bitWords j.graph)
    j.answer

def outputWords (j : Job) : List ℕ :=
  guardedTripleWords j.source j.graph j.answer j.n j.N

def outputSymbols (xs : List ℕ) : List Symbol := encode xs

private noncomputable def sizePolynomial : Polynomial ℕ :=
  C 10 * X + C 50

private noncomputable def stepsPolynomial : Polynomial ℕ :=
  C 100 * X + C 100

private theorem expanded_length (j : Job) :
    (outputSymbols (outputWords j)).length =
      (inputSymbols j).length + 4 := by
  change (encode (guardedTripleWords
    j.source j.graph j.answer j.n j.N)).length = _
  rw [HZPublicPairPhaseGuardProgram.expanded_word_eq]
  have hTwo : (encodeNat 2).length = 3 := by
    rw [HZBooleanPairSentinelSymbols.encodeNat_two]
    rfl
  simp [inputSymbols, tripleSymbols, encode,
    List.flatMap_cons, List.length_append, hTwo] <;> omega

private theorem program_bounded (j : Job) :
    ∃ t ≤ stepsPolynomial.eval (inputSymbols j).length,
      Executes dimensionGraphCallRelation
        (sizePolynomial.eval (inputSymbols j).length)
        phaseAwareGuardPass
        (ioStore Port.input none (inputSymbols j))
        (ioStore Port.output none
          (outputSymbols (outputWords j))) t := by
  let a := encode (bitWords j.source)
  let g := encode (bitWords j.graph)
  let b := encode (bitWords j.answer)
  let p := encode (outputWords j)
  let x := (inputSymbols j).length
  have hp : p.length = x + 4 := by
    simpa [p, x, outputSymbols] using expanded_length j
  have ha : a.length ≤ x := by
    simp [x, inputSymbols, tripleSymbols,
      List.length_append, a]
  have hg : g.length ≤ x := by
    simp [x, inputSymbols, tripleSymbols,
      encode, List.flatMap_cons,
      List.length_append, g]
    omega
  have hb : b.length ≤ x := by
    simp [x, inputSymbols, tripleSymbols,
      List.length_append, b]
    omega
  have hn : (encodeNat j.n).length ≤ x := by
    simp [x, inputSymbols, tripleSymbols,
      encode, List.flatMap_cons,
      List.length_append]
    omega
  have hN : (encodeNat j.N).length ≤ x := by
    simp [x, inputSymbols, tripleSymbols,
      encode, List.flatMap_cons,
      List.length_append]
    omega
  let t := 4 * a.length + 4 * (encodeNat j.n).length +
    4 * (encodeNat j.N).length + 4 * g.length +
    4 * b.length + 4 * p.length + 22
  have ht : t ≤ stepsPolynomial.eval x := by
    simp [t, stepsPolynomial]
    omega
  have hRun : Executes dimensionGraphCallRelation (sizePolynomial.eval x) phaseAwareGuardPass
      (frameStore none (inputSymbols j) [] [])
      (frameStore none [] [] (outputSymbols (outputWords j))) t :=
    phaseAwareGuardPass_exec
    dimensionGraphCallRelation
    (sizePolynomial.eval x)
    j.source j.graph j.answer j.n j.N
  have hInput : frameStore none (inputSymbols j) [] [] =
      ioStore Port.input none (inputSymbols j) := by
    simp only [frameStore, store, ioStore]
    congr 1
    funext port
    cases port <;> rfl
  have hOutput : frameStore none [] [] (outputSymbols (outputWords j)) =
      ioStore Port.output none (outputSymbols (outputWords j)) := by
    simp only [frameStore, store, ioStore]
    congr 1
    funext port
    cases port <;> rfl
  exact ⟨t, ht, by simpa only [hInput, hOutput] using hRun⟩

/-- This fixed finite machine expands the two true markers while
leaving all binary digits of the two dimensions untouched. -/
noncomputable def phaseAwareGuardFiniteComputer :
    FairDivision.Optimization.FiniteTM2.FiniteComputer
      inputSymbols outputSymbols outputWords :=
  Classical.choice
    (FairDivision.Optimization.LaxFiniteSubstitution.polytime
      dimensionGraphCallRelation dimensionGraphCallFiniteLibrary
      phaseAwareGuardPass
      Port.input Port.output none
      inputSymbols outputSymbols outputWords
      stepsPolynomial sizePolynomial
      program_bounded)

noncomputable def phaseAwareGuardTM2 :
    Turing.TM2ComputableInPolyTime
      inputSymbols outputSymbols outputWords :=
  phaseAwareGuardFiniteComputer.toTM2ComputableInPolyTime

theorem phaseAwareGuard_finitePolytime :
    FairDivision.Optimization.FiniteTM2.FinitePolytime
      inputSymbols outputSymbols outputWords :=
  ⟨phaseAwareGuardFiniteComputer⟩

end HZPublicPairPhaseGuardTM2
end FairDivision.FE.Hardness
