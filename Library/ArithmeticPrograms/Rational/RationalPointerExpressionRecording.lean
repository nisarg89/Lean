import ArithmeticPrograms.Rational.UniformRationalProgramRepresentation

/-!
# Constructive exact postorder records for pointer expression syntax

`PointerExpression` stores the origin of every actual restricted pointer
circuit call. Its constructive recursion produces the code sidecar of the
literal shared postorder Program, with no equality test between circuits
and no arbitrary choice of a pointer implementation.

-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformRationalProgramTable

open RationalCircuitProgram
open FairDivision.FE
open FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram

variable {N gs gp inputs : ℕ}

inductive PointerExpression (C : EOLCircuitPair N gs gp) : Expression inputs → Type
  | literal (q : ℚ) : PointerExpression C (.literal q)
  | coordinate (j : Fin inputs) : PointerExpression C (.coordinate j)
  | add {a b} : PointerExpression C a → PointerExpression C b → PointerExpression C (.add a b)
  | sub {a b} : PointerExpression C a → PointerExpression C b → PointerExpression C (.sub a b)
  | mul {a b} : PointerExpression C a → PointerExpression C b → PointerExpression C (.mul a b)
  | div {a b} : PointerExpression C a → PointerExpression C b → PointerExpression C (.div a b)
  | negate {a} : PointerExpression C a → PointerExpression C (.negate a)
  | maximum {a b} : PointerExpression C a → PointerExpression C b → PointerExpression C (.maximum a b)
  | minimum {a b} : PointerExpression C a → PointerExpression C b → PointerExpression C (.minimum a b)
  | leq {a b} : PointerExpression C a → PointerExpression C b → PointerExpression C (.leq a b)
  | less {a b} : PointerExpression C a → PointerExpression C b → PointerExpression C (.less a b)
  | equal {a b} : PointerExpression C a → PointerExpression C b → PointerExpression C (.equal a b)
  | select {c a b} : PointerExpression C c → PointerExpression C a → PointerExpression C b →
      PointerExpression C (.select c a b)
  | successor (j : Fin N) (args : Fin N → Expression inputs) :
      (∀ i, PointerExpression C (args i)) →
      PointerExpression C (.circuit N gs (outputCircuit C.successor j) C.successorScoped args)
  | predecessor (j : Fin N) (args : Fin N → Expression inputs) :
      (∀ i, PointerExpression C (args i)) →
      PointerExpression C (.circuit N gp (outputCircuit C.predecessor j) C.predecessorScoped args)

namespace PointerExpression

variable (C : EOLCircuitPair N gs gp)

def recording {e : Expression inputs} : PointerExpression C e → Recording C e.compile
  | .literal q =>
      (Recording.empty C).emit C (.literal q) (.literal q) (.literal q)
  | .coordinate j =>
      (Recording.empty C).emit C (.coordinate j) (.coordinate j.val) (.coordinate j)
  | .add a b =>
      let p := recording a |>.parallel C (recording b)
      p.emit C (.add _ _) (.binary addTag _ _) (.add _ _)
  | .sub a b =>
      let p := recording a |>.parallel C (recording b)
      p.emit C (.sub _ _) (.binary subTag _ _) (.sub _ _)
  | .mul a b =>
      let p := recording a |>.parallel C (recording b)
      p.emit C (.mul _ _) (.binary mulTag _ _) (.mul _ _)
  | .div a b =>
      let p := recording a |>.parallel C (recording b)
      p.emit C (.div _ _) (.binary divTag _ _) (.div _ _)
  | .negate a =>
      let p := recording a
      p.emit C (.negate _) (.unary negateTag _) (.negate _)
  | .maximum a b =>
      let p := recording a |>.parallel C (recording b)
      p.emit C (.maximum _ _) (.binary maximumTag _ _) (.maximum _ _)
  | .minimum a b =>
      let p := recording a |>.parallel C (recording b)
      p.emit C (.minimum _ _) (.binary minimumTag _ _) (.minimum _ _)
  | .leq a b =>
      let p := recording a |>.parallel C (recording b)
      p.emit C (.leq _ _) (.binary leqTag _ _) (.leq _ _)
  | .less a b =>
      let p := recording a |>.parallel C (recording b)
      p.emit C (.less _ _) (.binary lessTag _ _) (.less _ _)
  | .equal a b =>
      let p := recording a |>.parallel C (recording b)
      p.emit C (.equal _ _) (.binary equalTag _ _) (.equal _ _)
  | @PointerExpression.select _ _ _ _ _ ce ae be c a b =>
      let children (j : Fin 3) : Fragment inputs 1 := Fin.cases ce.compile (Fin.cases ae.compile (fun _ => be.compile)) j
      let records (j : Fin 3) : Recording C (children j) := by
        refine Fin.cases (recording c) ?_ j
        intro k
        exact Fin.cases (recording a) (fun _ => recording b) k
      let p := Recording.collect C 3 children records
      let outputs := (Fragment.collect 3 children).program.output
      by
        simpa only [Expression.compile,Expression.selectFragment,outputs,children] using
          p.emit C (.select (outputs 0) (outputs 1) (outputs 2)) (.select _ _ _) (.select _ _ _)
  | .successor j args r =>
      let p := Recording.collect C N (fun i => (args i).compile) (fun i => recording (r i))
      p.emit C (.circuit N gs (outputCircuit C.successor j) C.successorScoped _)
        (.pointerCall 0 j.val gs (List.ofFn (fun i => _))) (.successor j _)
  | .predecessor j args r =>
      let p := Recording.collect C N (fun i => (args i).compile) (fun i => recording (r i))
      p.emit C (.circuit N gp (outputCircuit C.predecessor j) C.predecessorScoped _)
        (.pointerCall 1 j.val gp (List.ofFn (fun i => _))) (.predecessor j _)

/-- A syntax-level branch over a finite coordinate remains constructive. -/
def finCases {D : ℕ} {a : Expression inputs} {f : Fin D → Expression inputs}
    (ha : PointerExpression C a) (hf : ∀ j, PointerExpression C (f j)) (i : Fin (D + 1)) :
    PointerExpression C (Fin.cases a f i) := Fin.cases ha hf i

def addFold (xs : List (Expression inputs)) (q : ℚ)
    (hx : ∀ e ∈ xs, PointerExpression C e) :
    PointerExpression C (xs.foldr Expression.add (.literal q)) := by
  induction xs with
  | nil => exact .literal q
  | cons e xs ih => exact .add (hx e (by simp)) (ih (fun a ha => hx a (by simp [ha])))

def maxFold (xs : List (Expression inputs)) (q : ℚ)
    (hx : ∀ e ∈ xs, PointerExpression C e) :
    PointerExpression C (xs.foldr Expression.maximum (.literal q)) := by
  induction xs with
  | nil => exact .literal q
  | cons e xs ih => exact .maximum (hx e (by simp)) (ih (fun a ha => hx a (by simp [ha])))

def minFold (xs : List (Expression inputs)) (q : ℚ)
    (hx : ∀ e ∈ xs, PointerExpression C e) :
    PointerExpression C (xs.foldr Expression.minimum (.literal q)) := by
  induction xs with
  | nil => exact .literal q
  | cons e xs ih => exact .minimum (hx e (by simp)) (ih (fun a ha => hx a (by simp [ha])))

def allList (xs : List (Expression inputs)) (hx : ∀ e ∈ xs, PointerExpression C e) :
    PointerExpression C (FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.allList xs) := by
  induction xs with
  | nil => exact .literal 1
  | cons e xs ih =>
      exact .select (hx e (by simp)) (ih (fun a ha => hx a (by simp [ha]))) (.literal 0)

end PointerExpression

end FairDivision.Optimization.UniformRationalProgramTable
