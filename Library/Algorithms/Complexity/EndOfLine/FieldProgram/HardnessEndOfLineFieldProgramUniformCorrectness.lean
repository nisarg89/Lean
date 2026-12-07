import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineFieldProgramUniformAndObservation
import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineFieldProgramUniformGlobalModels

/-!
# Complete actual FP field-source Program certificate

The structural compiler proof identifies every emitted instruction field and
actual output reference. The final theorem specializes the fixed template's
proved syntax equality and finite-index validity, so it has no evaluator,
uniformity, runtime, resource or canonical-child premise.

-/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformTemplate

open FairDivision.Optimization
open RationalCircuitProgram UniformRationalProgramTable UniformRationalPostorder
open Complexity
open FairDivision.FE

variable {N gs gp : ℕ}

/-- Canonical header values read by every actual template constructor. -/
private theorem context_dimensions (C : EOLCircuitPair N gs gp) (source : Fin N → Bool)
    (environment : ℕ → ℕ) (depth : ℕ) (z : Word) (h : Context C source environment depth z) :
    Term.inputCount z = 3 * N + 1 ∧ Term.arity z = N := by
  simp [Term.inputCount, Term.arity, h.1]

/-- Exact real code/output agreement of the actual uniform compiler. The
scoping and index predicates are purely syntax/finite arithmetic facts. -/
noncomputable def Term.compile_describes (t : Term) (C : EOLCircuitPair N gs gp) (source : Fin N → Bool)
    (environment : ℕ → ℕ) (depth : ℕ) (z : Word)
    (hContext : Context C source environment depth z) (hScoped : t.Scoped depth)
    (hValid : t.Valid N gs gp environment) :
    Describes C (t.expression C source environment).compile (t.compile z) := by
  induction t generalizing environment depth z with
  | literal q =>
      have hD := context_dimensions C source environment depth z hContext
      exact literal_describes C Term.inputCount Term.arity _ _ _ z hD.1 hD.2 q rfl rfl rfl
  | natural e =>
      have hD := context_dimensions C source environment depth z hContext
      have hE := e.eval_eq_data C source environment depth z hContext hScoped
      apply literal_describes C Term.inputCount Term.arity (fun _ => 0) e.eval (fun _ => 1)
        z hD.1 hD.2 (e.evalData N gs gp environment : ℚ)
      · exact (if_neg (not_lt.mpr (Nat.cast_nonneg _))).symm
      · simpa using hE
      · simp
  | sourceBit e =>
      have hD := context_dimensions C source environment depth z hContext
      have hE := e.eval_eq_data C source environment depth z hContext hScoped
      let j : Fin N := ⟨e.evalData N gs gp environment, hValid⟩
      have hSource : UniformInput.sourceBit (root z) (e.eval z) = if source j then 1 else 0 := by
        simpa [hContext.1, hE, j] using UniformInput.sourceBit_encode C source j
      have hIndex : e.evalData N gs gp environment < N := hValid
      simp only [Term.expression, Term.compile, dite_eq_left hIndex]
      apply literal_describes C Term.inputCount Term.arity (fun _ => 0)
        (fun z => UniformInput.sourceBit (root z) (e.eval z)) (fun _ => 1)
        z hD.1 hD.2 (if source j then 1 else 0)
      · cases source j <;> simp
      · cases h : source j <;> simpa [h] using hSource
      · cases source j <;> simp
  | coordinate e =>
      have hD := context_dimensions C source environment depth z hContext
      have hE := e.eval_eq_data C source environment depth z hContext hScoped
      have h := coordinate_describes C Term.inputCount Term.arity e.eval z hD.1 hD.2
        ⟨e.evalData N gs gp environment, hValid⟩ hE
      have hIndex : e.evalData N gs gp environment < 3 * N + 1 := hValid
      simpa only [Term.expression, dite_eq_left hIndex, Term.compile] using h
  | binary op a b ha hb =>
      have hD := context_dimensions C source environment depth z hContext
      exact binary_describes C Term.inputCount Term.arity op a.compile b.compile z hD.1 hD.2
        (a.expression C source environment) (b.expression C source environment)
        (ha environment depth z hContext hScoped.1 hValid.1)
        (hb environment depth z hContext hScoped.2 hValid.2)
  | negate a ha =>
      exact negate_describes C a.compile z (a.expression C source environment)
        (ha environment depth z hContext hScoped hValid)
  | select c a b hc ha hb =>
      have hD := context_dimensions C source environment depth z hContext
      exact select_describes C Term.inputCount Term.arity c.compile a.compile b.compile z hD.1 hD.2
        (c.expression C source environment) (a.expression C source environment) (b.expression C source environment)
        (hc environment depth z hContext hScoped.1 hValid.1)
        (ha environment depth z hContext hScoped.2.1 hValid.2.1)
        (hb environment depth z hContext hScoped.2.2 hValid.2.2)
  | ifIndex test a b ha hb =>
      have hTest := test.eval_iff_data C source environment depth z hContext hScoped.1
      by_cases h : test.evalData N gs gp environment
      · have hz := hTest.mpr h
        simpa [Term.compile, Term.expression, h, hz, Term.Valid] using
          ha environment depth z hContext hScoped.2.1 (by simpa [Term.Valid, h] using hValid)
      · have hz : ¬ test.eval z := fun hz => h (hTest.mp hz)
        simpa [Term.compile, Term.expression, h, hz, Term.Valid] using
          hb environment depth z hContext hScoped.2.2 (by simpa [Term.Valid, h] using hValid)
  | pointer pred output register body ih =>
      rcases hScoped with ⟨hOutputScope, hRegister, hBodyScope⟩
      subst register
      rcases hValid with ⟨hOutputValid, hBodies⟩
      have hD := context_dimensions C source environment depth z hContext
      have hOutput := output.eval_eq_data C source environment depth z hContext hOutputScope
      let j : Fin N := ⟨output.evalData N gs gp environment, hOutputValid⟩
      let args : Word → Word := fun u => body.compile (bind depth u)
      let actualArgs := fun i : Fin N => body.expression C source (Function.update environment depth i.val)
      have hArgs (i : Fin N) : Describes C (actualArgs i).compile (child args z i.val) := by
        simpa [args, actualArgs, child] using ih (Function.update environment depth i.val) (depth + 1)
          (bind depth (pair z (List.replicate i.val true))) (context_bind C source environment depth z hContext i.val)
          hBodyScope (hBodies i)
      have hGates : (if pred then UniformInput.predecessorGates (root z) else UniformInput.successorGates (root z)) =
          if pred then gp else gs := by cases pred <;> simp [hContext.1]
      have h := pointer_describes C pred Term.inputCount Term.arity Term.arity (fun _ => if pred then 1 else 0)
        output.eval (fun z => if pred then UniformInput.predecessorGates (root z)
          else UniformInput.successorGates (root z)) args z hD.1 hD.2 hD.2 rfl j hOutput hGates actualArgs hArgs
      simpa [Term.compile, Term.expression, hOutputValid, actualArgs, args, j] using h
  | fold op q count register body ih =>
      rcases hScoped with ⟨hCountScope, hRegister, hBodyScope⟩
      subst register
      have hD := context_dimensions C source environment depth z hContext
      have hCount := count.eval_eq_data C source environment depth z hContext hCountScope
      let k := count.evalData N gs gp environment
      let args : Word → Word := fun u => body.compile (bind depth u)
      let actualArgs := fun i : Fin k => body.expression C source (Function.update environment depth i.val)
      have hArgs (i : Fin k) : Describes C (actualArgs i).compile (child args z i.val) := by
        simpa [args, actualArgs, child] using ih (Function.update environment depth i.val) (depth + 1)
          (bind depth (pair z (List.replicate i.val true))) (context_bind C source environment depth z hContext i.val)
          hBodyScope (hValid i)
      have h := fold_describes C Term.inputCount Term.arity count.eval op q args z hD.1 hD.2 k hCount actualArgs hArgs
      simpa [Term.compile, Term.expression, args, actualArgs, k] using h
  | andFold count register body ih =>
      rcases hScoped with ⟨hCountScope, hRegister, hBodyScope⟩
      subst register
      have hD := context_dimensions C source environment depth z hContext
      have hCount := count.eval_eq_data C source environment depth z hContext hCountScope
      let k := count.evalData N gs gp environment
      let args : Word → Word := fun u => body.compile (bind depth u)
      let actualArgs := fun i : Fin k => body.expression C source (Function.update environment depth i.val)
      have hArgs (i : Fin k) : Describes C (actualArgs i).compile (child args z i.val) := by
        simpa [args, actualArgs, child] using ih (Function.update environment depth i.val) (depth + 1)
          (bind depth (pair z (List.replicate i.val true))) (context_bind C source environment depth z hContext i.val)
          hBodyScope (hValid i)
      have h := andFold_describes C Term.inputCount Term.arity count.eval args z hD.1 hD.2 k hCount actualArgs hArgs
      simpa [Term.compile, Term.expression, args, actualArgs, k] using h

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformTemplate

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformFormula

open UniformTemplate
open FairDivision.Optimization
open RationalCircuitProgram UniformRationalProgramTable UniformRationalPostorder
open Complexity
open FairDivision.FE

variable {N gs gp : ℕ}

/-- Complete canonical code/output agreement with the literal label Program.
There is no remaining field evaluator, source-generation or runtime premise. -/
noncomputable def sourceProgram_describes (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) :
    Describes C (FieldProgram.labelProgram C source) (sourceProgram (UniformInput.encode C source)) := by
  let initialContext := UniformTemplate.initial (UniformInput.encode C source)
  let args : UniformTemplate.Word → UniformTemplate.Word := fun u => labelTerm.compile (UniformTemplate.bind 0 u)
  let family := fun i : Fin (3 * N + 1) => (FieldProgram.labelExpression C source i).compile
  have hRoot := context_initial C source
  have hD : Term.inputCount initialContext = 3 * N + 1 ∧ Term.arity initialContext = N := by
    simp [initialContext, Term.inputCount, Term.arity, UniformTemplate.initial, UniformTemplate.root]
  have hArgs (i : Fin (3 * N + 1)) : Describes C (family i) (child args initialContext i.val) := by
    let environment := Function.update (fun _ : ℕ => 0) 0 i.val
    have hIndex : environment 0 < 3 * N + 1 := by simpa only [environment, Function.update_self] using i.isLt
    have hValid := labelTerm_valid C source environment hIndex
    have hMeaning := labelTerm_expression C source environment hIndex
    have h := labelTerm.compile_describes C source environment 1
      (UniformTemplate.bind 0 (pair initialContext (List.replicate i.val true)))
      (context_bind C source (fun _ => 0) 0 initialContext hRoot i.val) labelTerm_scoped hValid
    simpa [family, args, child, hMeaning, environment] using h
  have h := Describes.collect C (3 * N + 1) family args Term.inputCount Term.arity Term.inputCount
    initialContext hD.1 hD.2 hD.1 hArgs
  simpa [sourceProgram, contextProgram, initialContext, FieldProgram.labelProgram,
    Expression.vectorCompile, family, args] using h

/-- A proposition-valued release theorem for downstream certificate bundles. -/
theorem sourceProgram_correct (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) :
    Nonempty (Describes C (FieldProgram.labelProgram C source) (sourceProgram (UniformInput.encode C source))) :=
  ⟨sourceProgram_describes C source⟩

/-- The actual source algorithm and its exact canonical instruction/output
meaning are provided together, with no implementation premise. -/
theorem sourceProgram_certificate : sourceProgram ∈ FP ∧
    ∀ (N gs gp : ℕ) (C : EOLCircuitPair N gs gp) (source : Fin N → Bool),
      Nonempty (Describes C (FieldProgram.labelProgram C source) (sourceProgram (UniformInput.encode C source))) :=
  ⟨sourceProgram_mem_FP, fun _ _ _ C source => sourceProgram_correct C source⟩

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformFormula
