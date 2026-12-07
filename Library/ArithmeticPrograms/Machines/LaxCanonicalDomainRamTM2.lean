import Lax759944Proofs.RamToTM.Polytime
import Lax808846Proofs.Simulation
import Lax109476Proofs.RamAutomaticLayout
import Lax218471.PolynomialTime
import ArithmeticPrograms.Machines.FiniteTM2Polytime
import ArithmeticPrograms.RAM.FiniteRamToTM
import Mathlib.Tactic

/-!
# Polynomial TM2 simulation on a typed canonical input domain

The general RAM-to-TM theorem is stated for a total word function.  A
certificate's input may instead be a typed family of canonical words.
The same proved simulator applies directly: one bounded IMP+ run is
required for each typed input, with a uniform polynomial word and time
envelope.  Behavior on other word lists is irrelevant to this theorem.


-/

set_option autoImplicit false

namespace FairDivision.Optimization.LaxCanonicalDomainRamTM2

open Turing TM2 Polynomial
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax808846Proofs.Compile Lax808846Proofs.Simulation
open Lax759944.BinaryWordEncoding
open Lax759944Proofs.RamToTM
open Lax218471.PolynomialTime
open FairDivision.Optimization.FiniteTM2

theorem finitePolytime_of_bounded_runs
    {α : Type} (raw output : α → List ℕ)
    (c : Com) (layout : Layout) (B K : α → ℕ)
    (ext : α → String → ℕ) (W T : Polynomial ℕ)
    (hok : Com.Ok layout c)
    (hfit : ∀ a, layout.FitsWords (B a)
      (simulationWordWidth W (raw a)))
    (hwords : ∀ a, Lax759944.RamPolytime.FitsInWords (W.eval (bitSize (raw a)))
      (((raw a).length :: raw a) ++ output a))
    (hinput : ∀ a, ∀ v ∈ (raw a).length :: raw a, v < B a)
    (hrun : ∀ a, ∃ τ : Env,
      Run (B a) c
        (initEnv (ext a) ((raw a).length :: raw a)) τ (K a) ∧
      τ.out = output a)
    (hcost : ∀ a, layout.const * K a + 1 ≤
      T.eval (bitSize (raw a))) :
    FinitePolytime (fun a => encode (raw a)) encode output := by
  let p := compileProgram layout c
  let sourceWidth : Polynomial ℕ := polynomialSimpleMajorant W + 1
  apply FairDivision.Optimization.FiniteRamToTM.of_uniform_current_runs
    raw (id : List ℕ → List ℕ) output p sourceWidth T
  intro a
  constructor
  · intro z hz
    have hmajor : W.eval (bitSize (raw a)) ≤
        sourceWidth.eval (bitSize (raw a)) := by
      have hh := polynomial_eval_le_simpleMajorant W (bitSize (raw a))
      simp only [sourceWidth, eval_add, eval_one]
      omega
    exact (hwords a z hz).trans_le
      (Nat.pow_le_pow_right (by decide) hmajor)
  · intro w hw
    have hsource : sourceWidth.eval (bitSize (raw a)) =
        simulationWordWidth W (raw a) := by
      simp [sourceWidth, simulationWordWidth]
    have hwidth : simulationWordWidth W (raw a) ≤ w := by
      simpa only [hsource] using hw
    have hfit' : layout.FitsWords (B a) w := {
      one_lt := (hfit a).one_lt
      bound := (hfit a).bound.trans
        (Nat.pow_le_pow_right (by decide) hwidth)
      span := (hfit a).span.trans
        (Nat.pow_le_pow_right (by decide) hwidth) }
    obtain ⟨τ, hbounded, hout⟩ := hrun a
    obtain ⟨k, hk, hbig⟩ := hbounded
    obtain ⟨t, ht, hram⟩ :=
      compileProgram_runsTo hfit' hok (hinput a) hbig
    refine ⟨t, ?_, ?_⟩
    · exact ht.trans ((Nat.add_le_add_right
        (Nat.mul_le_mul_left layout.const hk) 1).trans (hcost a))
    · simpa only [p, hout, id_eq] using hram


theorem polytime_of_bounded_runs
    {α : Type} (raw output : α → List ℕ)
    (c : Com) (layout : Layout) (B K : α → ℕ)
    (ext : α → String → ℕ) (W T : Polynomial ℕ)
    (hok : Com.Ok layout c)
    (hfit : ∀ a, layout.FitsWords (B a)
      (simulationWordWidth W (raw a)))
    (hwords : ∀ a, Lax759944.RamPolytime.FitsInWords (W.eval (bitSize (raw a)))
      (((raw a).length :: raw a) ++ output a))
    (hinput : ∀ a, ∀ v ∈ (raw a).length :: raw a, v < B a)
    (hrun : ∀ a, ∃ τ : Env,
      Run (B a) c
        (initEnv (ext a) ((raw a).length :: raw a)) τ (K a) ∧
      τ.out = output a)
    (hcost : ∀ a, layout.const * K a + 1 ≤
      T.eval (bitSize (raw a))) :
    Polytime (fun a => encode (raw a)) encode output := by
  exact (finitePolytime_of_bounded_runs raw output c layout B K ext W T
    hok hfit hwords hinput hrun hcost).toPolytime

/-- The same machine may be viewed as an identity adapter between two
encodings of the same typed input.  This is the form used when a subsequent
certificate machine retains the typed FE query as its mathematical input. -/
theorem finitePolytime_identity_encoding
    {α : Type} (raw output : α → List ℕ)
    (c : Com) (layout : Layout) (B K : α → ℕ)
    (ext : α → String → ℕ) (W T : Polynomial ℕ)
    (hok : Com.Ok layout c)
    (hfit : ∀ a, layout.FitsWords (B a)
      (simulationWordWidth W (raw a)))
    (hwords : ∀ a, Lax759944.RamPolytime.FitsInWords (W.eval (bitSize (raw a)))
      (((raw a).length :: raw a) ++ output a))
    (hinput : ∀ a, ∀ v ∈ (raw a).length :: raw a, v < B a)
    (hrun : ∀ a, ∃ τ : Env,
      Run (B a) c
        (initEnv (ext a) ((raw a).length :: raw a)) τ (K a) ∧
      τ.out = output a)
    (hcost : ∀ a, layout.const * K a + 1 ≤
      T.eval (bitSize (raw a))) :
    FinitePolytime (fun a => encode (raw a))
      (fun a => encode (output a)) (id : α → α) := by
  obtain ⟨machine⟩ := finitePolytime_of_bounded_runs raw output c layout
    B K ext W T hok hfit hwords hinput hrun hcost
  exact ⟨{
    tm := machine.tm
    inputAlphabet := machine.inputAlphabet
    outputAlphabet := machine.outputAlphabet
    time := machine.time
    outputsFun := machine.outputsFun
    workingAlphabetFinite := machine.workingAlphabetFinite }⟩


theorem polytime_identity_encoding
    {α : Type} (raw output : α → List ℕ)
    (c : Com) (layout : Layout) (B K : α → ℕ)
    (ext : α → String → ℕ) (W T : Polynomial ℕ)
    (hok : Com.Ok layout c)
    (hfit : ∀ a, layout.FitsWords (B a)
      (simulationWordWidth W (raw a)))
    (hwords : ∀ a, Lax759944.RamPolytime.FitsInWords (W.eval (bitSize (raw a)))
      (((raw a).length :: raw a) ++ output a))
    (hinput : ∀ a, ∀ v ∈ (raw a).length :: raw a, v < B a)
    (hrun : ∀ a, ∃ τ : Env,
      Run (B a) c
        (initEnv (ext a) ((raw a).length :: raw a)) τ (K a) ∧
      τ.out = output a)
    (hcost : ∀ a, layout.const * K a + 1 ≤
      T.eval (bitSize (raw a))) :
    Polytime (fun a => encode (raw a))
      (fun a => encode (output a)) (id : α → α) := by
  exact (finitePolytime_identity_encoding raw output c layout B K ext W T
    hok hfit hwords hinput hrun hcost).toPolytime

end FairDivision.Optimization.LaxCanonicalDomainRamTM2
