import Mathlib.Data.List.GetD
import ArithmeticPrograms.CircuitCompiler.AIGExpressionCorrectness

/-! A concrete atom environment obtained from the literal AIG assignment.
This connects expression macros to application registers without choosing
or supplying an external word evaluator. -/

set_option autoImplicit false

namespace FairDivision.Optimization.AIGExpression

open Std.Sat AIGRawBuilder

variable {α : Type} [Hashable α] [DecidableEq α] {w : ℕ}

def wordValue (aig : AIG α) (assign : α → Bool) (word : Word w) : BitVec w :=
  (BitVec.ofBoolListLE (List.ofFn (fun i : Fin w => denoteWire aig assign (word i)))).cast
    (by simp)

@[simp] theorem wordValue_bit (aig : AIG α) (assign : α → Bool)
    (word : Word w) (i : Fin w) :
    (wordValue aig assign word).getLsbD i.val = denoteWire aig assign (word i) := by
  simp only [wordValue, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt), List.getElem_ofFn]

theorem wordValue_eq (aig : AIG α) (assign : α → Bool) (word : Word w)
    (value : BitVec w) (h : Represents aig assign word value) :
    wordValue aig assign word = value := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [wordValue_bit aig assign word ⟨i, hi⟩, h.2 ⟨i, hi⟩]

def Expr.Valid {s : «Sort»} (e : Expr w s) (aig : AIG α) : Prop :=
  e.Reads aig (fun _ => false) (denoteWire aig (fun _ => false))
    (wordValue aig (fun _ => false))

/-- Validity only concerns addresses, so it is independent of assignments. -/
theorem Expr.valid_reads {s : «Sort»} (e : Expr w s) (aig : AIG α)
    (assign : α → Bool) (h : e.Valid aig) :
    e.Reads aig assign (denoteWire aig assign) (wordValue aig assign) := by
  induction e with
  | bit r => exact ⟨h.1, rfl⟩
  | word r => exact ⟨h.1, fun i => (wordValue_bit aig assign r i).symm⟩
  | literal _ => trivial
  | not a ih => exact ih h
  | binary op a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | ite c a b ihc iha ihb => exact ⟨ihc h.1, iha h.2.1, ihb h.2.2⟩

def Expr.evalIn {s : «Sort»} (e : Expr w s) (aig : AIG α) (assign : α → Bool) : Value w s :=
  e.eval (denoteWire aig assign) (wordValue aig assign)

theorem Expr.compiled_eval {s : «Sort»} (e : Expr w s) (aig : AIG α)
    (assign : α → Bool) (h : e.Valid aig) :
    RepresentsValue s (e.compile aig).2 assign (e.compile aig).1 (e.evalIn aig assign) :=
  e.compile_correct aig assign _ _ (e.valid_reads aig assign h)

end FairDivision.Optimization.AIGExpression
