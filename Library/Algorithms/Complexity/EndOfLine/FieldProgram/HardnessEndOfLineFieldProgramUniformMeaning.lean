import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineFieldProgramUniformFormula
import ArithmeticPrograms.Rational.RationalPointerExpressionRecording
import ArithmeticPrograms.Rational.UniformRationalCollectObservation
import ArithmeticPrograms.Rational.UniformRationalFoldLaws

/-!
# Exact typed expression meaning of the fixed uniform field template

The interpretation is syntax, not an abstract field evaluator. Bounded
register updates describe the same literal loop environment used by the
actual FP source writer. Scopedness concerns register addresses; validity
concerns bounded source/coordinate/pointer indices. The final field proof
will discharge these finite arithmetic properties rather than take them as
runtime or implementation assumptions.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformTemplate

open FairDivision.Optimization
open RationalCircuitProgram UniformRationalProgramTable
open FairDivision.FE

variable {N gs gp : ℕ}

namespace Index

def evalData (N gs gp : ℕ) (environment : ℕ → ℕ) : Index → ℕ
  | .literal n => n
  | .bits => N
  | .successorGates => gs
  | .predecessorGates => gp
  | .variable k => environment k
  | .add a b => a.evalData N gs gp environment + b.evalData N gs gp environment
  | .sub a b => a.evalData N gs gp environment - b.evalData N gs gp environment
  | .mul a b => a.evalData N gs gp environment * b.evalData N gs gp environment
  | .div a b => a.evalData N gs gp environment / b.evalData N gs gp environment
  | .mod a b => a.evalData N gs gp environment % b.evalData N gs gp environment

def Scoped (depth : ℕ) : Index → Prop
  | .literal _ | .bits | .successorGates | .predecessorGates => True
  | .variable k => k < depth
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b => a.Scoped depth ∧ b.Scoped depth

noncomputable instance (depth : ℕ) (e : Index) : Decidable (e.Scoped depth) := by
  induction e <;> dsimp [Scoped] <;> infer_instance

end Index

namespace Test

def evalData (N gs gp : ℕ) (environment : ℕ → ℕ) : Test → Prop
  | .equal a b => a.evalData N gs gp environment = b.evalData N gs gp environment
  | .less a b => a.evalData N gs gp environment < b.evalData N gs gp environment
  | .leq a b => a.evalData N gs gp environment ≤ b.evalData N gs gp environment
  | .and a b => a.evalData N gs gp environment ∧ b.evalData N gs gp environment
  | .or a b => a.evalData N gs gp environment ∨ b.evalData N gs gp environment
  | .not a => ¬ a.evalData N gs gp environment

def decideEvalData (N gs gp : ℕ) (environment : ℕ → ℕ) :
    (t : Test) → Decidable (t.evalData N gs gp environment)
  | .equal _ _ => by unfold evalData; infer_instance
  | .less _ _ => by unfold evalData; infer_instance
  | .leq _ _ => by unfold evalData; infer_instance
  | .and a b => @instDecidableAnd _ _
      (decideEvalData N gs gp environment a) (decideEvalData N gs gp environment b)
  | .or a b => @instDecidableOr _ _
      (decideEvalData N gs gp environment a) (decideEvalData N gs gp environment b)
  | .not a => @instDecidableNot _ (decideEvalData N gs gp environment a)

instance (N gs gp : ℕ) (environment : ℕ → ℕ) (t : Test) :
    Decidable (t.evalData N gs gp environment) := decideEvalData N gs gp environment t

def Scoped (depth : ℕ) : Test → Prop
  | .equal a b | .less a b | .leq a b => a.Scoped depth ∧ b.Scoped depth
  | .and a b | .or a b => a.Scoped depth ∧ b.Scoped depth
  | .not a => a.Scoped depth

noncomputable instance (depth : ℕ) (t : Test) : Decidable (t.Scoped depth) := by
  induction t <;> dsimp [Scoped] <;> infer_instance

end Test

/-- Exactly the word-level environment facts read by a scoped template. -/
def Context (C : EOLCircuitPair N gs gp) (source : Fin N → Bool)
    (environment : ℕ → ℕ) (depth : ℕ) (z : Word) : Prop :=
  root z = UniformInput.encode C source ∧
    ∀ j < depth, UniformNatTable.slot («variables» z) j = environment j

theorem context_initial (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) :
    Context C source (fun _ => 0) 0 (initial (UniformInput.encode C source)) := by
  simp [Context, initial, root]

theorem context_bind (C : EOLCircuitPair N gs gp) (source : Fin N → Bool)
    (environment : ℕ → ℕ) (depth : ℕ) (z : Word) (h : Context C source environment depth z) (i : ℕ) :
    Context C source (Function.update environment depth i) (depth + 1)
      (bind depth (Complexity.pair z (List.replicate i true))) := by
  refine ⟨by simpa using h.1, ?_⟩
  intro j hj
  rw [variable_bind depth j z i (by omega)]
  by_cases heq : j = depth
  · simp [heq]
  · simp [heq, h.2 j (by omega), Function.update_of_ne heq]

theorem Index.eval_eq_data (e : Index) (C : EOLCircuitPair N gs gp) (source : Fin N → Bool)
    (environment : ℕ → ℕ) (depth : ℕ) (z : Word)
    (hContext : Context C source environment depth z) (hScoped : e.Scoped depth) :
    e.eval z = e.evalData N gs gp environment := by
  induction e with
  | literal k => rfl
  | bits => simpa [Index.eval, Index.evalData, hContext.1]
  | successorGates => simpa [Index.eval, Index.evalData, hContext.1]
  | predecessorGates => simpa [Index.eval, Index.evalData, hContext.1]
  | «variable» k => exact hContext.2 k hScoped
  | add a b ha hb | sub a b ha hb | mul a b ha hb | div a b ha hb | mod a b ha hb =>
      simp only [Index.eval, Index.evalData, ha hScoped.1, hb hScoped.2]

theorem Test.eval_iff_data (t : Test) (C : EOLCircuitPair N gs gp) (source : Fin N → Bool)
    (environment : ℕ → ℕ) (depth : ℕ) (z : Word)
    (hContext : Context C source environment depth z) (hScoped : t.Scoped depth) :
    t.eval z ↔ t.evalData N gs gp environment := by
  induction t with
  | equal a b | less a b | leq a b =>
      simp only [Test.eval, Test.evalData, a.eval_eq_data C source environment depth z hContext hScoped.1,
        b.eval_eq_data C source environment depth z hContext hScoped.2]
  | and a b ha hb | or a b ha hb =>
      simp only [Test.eval, Test.evalData, ha hScoped.1, hb hScoped.2]
  | not a ha => simpa only [Test.eval, Test.evalData] using not_congr (ha hScoped)

namespace Binary

def expression {inputs : ℕ} : Binary → Expression inputs → Expression inputs → Expression inputs
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div
  | .maximum => .maximum | .minimum => .minimum
  | .leq => .leq | .less => .less | .equal => .equal

end Binary

namespace Term

def Scoped (depth : ℕ) : Term → Prop
  | .literal _ => True
  | .natural e | .sourceBit e | .coordinate e => e.Scoped depth
  | .binary _ a b => a.Scoped depth ∧ b.Scoped depth
  | .negate a => a.Scoped depth
  | .select c a b => c.Scoped depth ∧ a.Scoped depth ∧ b.Scoped depth
  | .ifIndex t a b => t.Scoped depth ∧ a.Scoped depth ∧ b.Scoped depth
  | .pointer _ output register body => output.Scoped depth ∧ register = depth ∧ body.Scoped (depth + 1)
  | .fold _ _ count register body | .andFold count register body =>
      count.Scoped depth ∧ register = depth ∧ body.Scoped (depth + 1)

noncomputable instance (depth : ℕ) (t : Term) : Decidable (t.Scoped depth) := by
  induction t generalizing depth <;> dsimp [Scoped] <;> infer_instance

/-- Mathematical index validity, discharged by the final actual field
formula from finite coordinate bounds. No machine/evaluator appears here. -/
def Valid (N gs gp : ℕ) (environment : ℕ → ℕ) : Term → Prop
  | .literal _ | .natural _ => True
  | .sourceBit e => e.evalData N gs gp environment < N
  | .coordinate e => e.evalData N gs gp environment < 3 * N + 1
  | .binary _ a b => a.Valid N gs gp environment ∧ b.Valid N gs gp environment
  | .negate a => a.Valid N gs gp environment
  | .select c a b => c.Valid N gs gp environment ∧ a.Valid N gs gp environment ∧ b.Valid N gs gp environment
  | .ifIndex t a b => if t.evalData N gs gp environment then a.Valid N gs gp environment else b.Valid N gs gp environment
  | .pointer _ output register body => output.evalData N gs gp environment < N ∧
      ∀ i : Fin N, body.Valid N gs gp (Function.update environment register i.val)
  | .fold _ _ count register body | .andFold count register body =>
      ∀ i : Fin (count.evalData N gs gp environment), body.Valid N gs gp (Function.update environment register i.val)

/-- Exact syntax meaning, including the original order of every finite fold.
The default cases only make this interpreter total on invalid template data. -/
def expression (C : EOLCircuitPair N gs gp) (source : Fin N → Bool)
    (environment : ℕ → ℕ) : Term → Expression (3 * N + 1)
  | .literal q => .literal q
  | .natural e => .literal (e.evalData N gs gp environment)
  | .sourceBit e =>
      let i := e.evalData N gs gp environment
      if hi : i < N then .literal (if source ⟨i, hi⟩ then 1 else 0) else .literal 0
  | .coordinate e =>
      let i := e.evalData N gs gp environment
      if hi : i < 3 * N + 1 then .coordinate ⟨i, hi⟩ else .literal 0
  | .binary op a b => op.expression (a.expression C source environment) (b.expression C source environment)
  | .negate a => .negate (a.expression C source environment)
  | .select c a b => .select (c.expression C source environment) (a.expression C source environment) (b.expression C source environment)
  | .ifIndex t a b => if t.evalData N gs gp environment then a.expression C source environment else b.expression C source environment
  | .pointer pred output register body =>
      let j := output.evalData N gs gp environment
      if hj : j < N then
        let args := fun i : Fin N => body.expression C source (Function.update environment register i.val)
        if pred then .circuit N gp (outputCircuit C.predecessor ⟨j, hj⟩) C.predecessorScoped args
        else .circuit N gs (outputCircuit C.successor ⟨j, hj⟩) C.successorScoped args
      else .literal 0
  | .fold op q count register body =>
      (List.ofFn (fun i : Fin (count.evalData N gs gp environment) =>
        body.expression C source (Function.update environment register i.val))).foldr op.expression (.literal q)
  | .andFold count register body =>
      FieldProgram.allList (List.ofFn (fun i : Fin (count.evalData N gs gp environment) =>
        body.expression C source (Function.update environment register i.val)))

/-- Every interpreted template has a constructive exact actual-pointer
recording. This identifies literal source circuit calls, not semantic oracles. -/
noncomputable def pointerExpression (C : EOLCircuitPair N gs gp) (source : Fin N → Bool)
    (environment : ℕ → ℕ) (t : Term) : PointerExpression C (t.expression C source environment) := by
  induction t generalizing environment with
  | literal q => exact .literal q
  | natural e => exact .literal _
  | sourceBit e => dsimp only [expression]; split <;> exact .literal _
  | coordinate e => dsimp only [expression]; split; exact .coordinate _; exact .literal 0
  | binary op a b ha hb =>
      cases op <;> first
      | exact .add (ha _) (hb _)
      | exact .sub (ha _) (hb _)
      | exact .mul (ha _) (hb _)
      | exact .div (ha _) (hb _)
      | exact .maximum (ha _) (hb _)
      | exact .minimum (ha _) (hb _)
      | exact .leq (ha _) (hb _)
      | exact .less (ha _) (hb _)
      | exact .equal (ha _) (hb _)
  | negate a ha => exact .negate (ha _)
  | select c a b hc ha hb => exact .select (hc _) (ha _) (hb _)
  | ifIndex test a b ha hb => unfold expression; split; exact ha _; exact hb _
  | pointer pred output register body ih =>
      dsimp only [expression]
      split
      · cases pred <;> simp only [Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
        · exact .successor _ _ (fun i => ih _)
        · exact .predecessor _ _ (fun i => ih _)
      · exact .literal 0
  | fold op q count register body ih =>
      have hCombine (a b : Expression (3 * N + 1))
          (ha : PointerExpression C a) (hb : PointerExpression C b) :
          PointerExpression C (op.expression a b) := by
        cases op <;> first
        | exact .add ha hb
        | exact .sub ha hb
        | exact .mul ha hb
        | exact .div ha hb
        | exact .maximum ha hb
        | exact .minimum ha hb
        | exact .leq ha hb
        | exact .less ha hb
        | exact .equal ha hb
      have hFold (l : ℕ) (f : Fin l → Expression (3 * N + 1))
          (hf : ∀ j, PointerExpression C (f j)) :
          PointerExpression C ((List.ofFn f).foldr op.expression (.literal q)) := by
        induction l with
        | zero => exact .literal q
        | succ l ihList =>
            rw [List.ofFn_succ]
            exact hCombine _ _ (hf 0) (ihList (fun j => f j.succ) (fun j => hf j.succ))
      exact hFold _ _ (fun _ => ih _)
  | andFold count register body ih =>
      have hFold (l : ℕ) (f : Fin l → Expression (3 * N + 1))
          (hf : ∀ j, PointerExpression C (f j)) :
          PointerExpression C (FieldProgram.allList (List.ofFn f)) := by
        induction l with
        | zero => exact .literal 1
        | succ l ihList =>
            rw [List.ofFn_succ]
            exact .select (hf 0) (ihList (fun j => f j.succ) (fun j => hf j.succ)) (.literal 0)
      exact hFold _ _ (fun _ => ih _)

end Term

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformTemplate
