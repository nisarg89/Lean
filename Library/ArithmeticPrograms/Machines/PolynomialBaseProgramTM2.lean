import ArithmeticPrograms.WordPrograms.RestrictedImpToTMPolytime
import ArithmeticPrograms.WordPrograms.FixedAgentOutputWordBound
import ArithmeticPrograms.RAM.RamLayoutBaseMonotonicity
import ArithmeticPrograms.Machines.FiniteTM2Polytime
import Mathlib.Tactic

/-!
# Shared finite-machine transport for a polynomial binary RAM base

A concrete fixed command may require a base with more than linearly
many bits. This adapter reuses the existing restricted RAM simulation,
automatic layout and bounded-output theorem. Applications supply only
their actual counted run, input-word bounds and instruction polynomial.
No additional machine or arithmetic algorithm is introduced.
-/

set_option autoImplicit false

namespace FairDivision.FE.PolynomialBaseProgramTM2

open Lax808846Proofs.Imp Lax808846Proofs.Compile
open Lax808846Proofs.Reasoning
open Lax759944.BinaryWordEncoding
open Lax759944Proofs.RamToTM
open FairDivision.Optimization.FiniteTM2
open Polynomial

def base (exponent : Polynomial ℕ) (input : List ℕ) : ℕ :=
  2 ^ exponent.eval (bitSize input)

noncomputable def wordPolynomial (c : Com) (exponent : Polynomial ℕ) : Polynomial ℕ :=
  exponent + C (1 + Lax109476Proofs.RamTransfer.layoutAllowance
    (Lax109476Proofs.RamAutomaticLayout.layout c))

noncomputable def timePolynomial (c : Com) (instructions : Polynomial ℕ) : Polynomial ℕ :=
  C (Lax109476Proofs.RamAutomaticLayout.layout c).const * instructions + 1

theorem finitePolytime_of_spec
    {α β : Type} (ea : α → List ℕ) (eb : β → List ℕ) (f : α → β)
    (c : Com) (extent : α → String → ℕ)
    (exponent instructions : Polynomial ℕ) (K : α → ℕ)
    (hPositive : ∀ a, 0 < exponent.eval (bitSize (ea a)))
    (hSpec : ∀ a, Spec (base exponent (ea a))
      (fun σ => σ = initEnv (extent a) ((ea a).length :: ea a))
      c (fun _ τ => τ.out = eb (f a)) (K a))
    (hInput : ∀ a, ∀ u ∈ (ea a).length :: ea a, u < base exponent (ea a))
    (hInstructions : ∀ a, K a ≤ instructions.eval (bitSize (ea a))) :
    FinitePolytime (fun a => encode (ea a)) (fun b => encode (eb b)) f := by
  apply restrictedImpSpec_to_finiteTuringPolytime ea eb f c extent
    (fun a => base exponent (ea a)) K
    (wordPolynomial c exponent) (timePolynomial c instructions)
  · exact hSpec
  · exact hInput
  · intro a
    let Layout := Lax109476Proofs.RamAutomaticLayout.layout c
    let v := exponent.eval (bitSize (ea a)) + 1
    have hOne : 1 < base exponent (ea a) := by
      exact Nat.one_lt_pow (Nat.ne_of_gt (hPositive a)) (by decide)
    have hBase : base exponent (ea a) ≤ 2 ^ v :=
      Nat.pow_le_pow_right (by decide) (by dsimp [v]; omega)
    have hEval : (wordPolynomial c exponent).eval (bitSize (ea a)) =
        v + Lax109476Proofs.RamTransfer.layoutAllowance Layout := by
      simp [wordPolynomial, v, Layout]
      omega
    have hWidth : v + Lax109476Proofs.RamTransfer.layoutAllowance Layout ≤
        simulationWordWidth (wordPolynomial c exponent) (ea a) := by
      rw [← hEval]
      exact (polynomial_eval_le_simpleMajorant _ _).trans
        (by simp [simulationWordWidth])
    exact FairDivision.Optimization.RamLayoutBaseMonotonicity.fits_of_base_le_pow Layout (base exponent (ea a)) v _
      hOne (by dsimp [v]; omega) hBase hWidth
  · intro a u hu
    obtain ⟨τ, hRun, hOutput⟩ := (hSpec a)
      (initEnv (extent a) ((ea a).length :: ea a)) rfl
    have hOutputBound : ∀ z ∈ eb (f a), z < base exponent (ea a) := by
      rw [← hOutput]
      exact FixedAgentOutputWordBound.output_bounded hRun (by simp [initEnv])
    have huBase : u < base exponent (ea a) :=
      (List.mem_append.mp hu).elim (hInput a u) (hOutputBound u)
    have hSize : Nat.size (base exponent (ea a)) ≤
        (wordPolynomial c exponent).eval (bitSize (ea a)) := by
      simp [base, wordPolynomial, Nat.size_pow]
    exact huBase.trans ((Nat.lt_size_self _).trans_le
      (Nat.pow_le_pow_right (by decide) hSize))
  · intro a
    have h := hInstructions a
    simp only [timePolynomial, eval_add, eval_mul, eval_C, eval_one]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h) 1

end FairDivision.FE.PolynomialBaseProgramTM2
