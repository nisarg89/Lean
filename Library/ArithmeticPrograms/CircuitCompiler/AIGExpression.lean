import ArithmeticPrograms.CircuitCompiler.AIGExpressionOperations

/-!
# Typed finite expressions over the verified upstream bit-blasters

Expressions implement bounded arithmetic macros. Rational program registers
are shared across instructions, so this syntax does not unroll a complete
program or a supplied Boolean circuit. All arithmetic primitives directly
reuse Std's existing bit-blasters.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.AIGExpression

open Std.Sat AIGRawBuilder

inductive Expr (w : ℕ) : «Sort» → Type where
  | bit (wire : Wire) : Expr w .bit
  | word (wire : Word w) : Expr w .word
  | literal {s : «Sort»} (value : Value w s) : Expr w s
  | not (a : Expr w .bit) : Expr w .bit
  | binary {a b c : «Sort»} (op : Binary a b c) (left : Expr w a) (right : Expr w b) : Expr w c
  | ite {s : «Sort»} (condition : Expr w .bit) (left right : Expr w s) : Expr w s

namespace Expr

variable {w : ℕ}

abbrev literalBit (b : Bool) : Expr w .bit := .literal b
abbrev literalWord (v : BitVec w) : Expr w .word := .literal v
abbrev and (a b : Expr w .bit) : Expr w .bit := .binary .and a b
abbrev or (a b : Expr w .bit) : Expr w .bit := .binary .or a b
abbrev xor (a b : Expr w .bit) : Expr w .bit := .binary .xor a b
abbrev beq (a b : Expr w .bit) : Expr w .bit := .binary .beq a b
abbrev add (a b : Expr w .word) : Expr w .word := .binary .add a b
abbrev sub (a b : Expr w .word) : Expr w .word := .binary .sub a b
abbrev mul (a b : Expr w .word) : Expr w .word := .binary .mul a b
abbrev eq (a b : Expr w .word) : Expr w .bit := .binary .eq a b
abbrev lt (a b : Expr w .word) : Expr w .bit := .binary .lt a b

def eval {s : «Sort»} (e : Expr w s) (bits : Wire → Bool)
    (words : Word w → BitVec w) : Value w s :=
  match e with
  | .bit r => bits r
  | .word r => words r
  | .literal v => v
  | .not a => !a.eval bits words
  | .binary op a b => op.eval (a.eval bits words) (b.eval bits words)
  | .ite c a b => _root_.cond (c.eval bits words : Bool) (a.eval bits words) (b.eval bits words)

def size {s : «Sort»} : Expr w s → ℕ
  | .bit _ | .word _ | .literal _ => 1
  | .not a => a.size + 1
  | .binary _ a b => a.size + b.size + 1
  | .ite c a b => c.size + a.size + b.size + 1

/-- An environment only needs to describe atom occurrences in this expression. -/
def Reads {α : Type} [Hashable α] [DecidableEq α] {s : «Sort»}
    (aig : AIG α) (assign : α → Bool) (bits : Wire → Bool)
    (words : Word w → BitVec w) : Expr w s → Prop
  | .bit r => RepresentsBit aig assign r (bits r)
  | .word r => Represents aig assign r (words r)
  | .literal _ => True
  | .not a => a.Reads aig assign bits words
  | .binary _ a b => a.Reads aig assign bits words ∧ b.Reads aig assign bits words
  | .ite c a b => c.Reads aig assign bits words ∧ a.Reads aig assign bits words ∧
      b.Reads aig assign bits words

def compile {α : Type} [Hashable α] [DecidableEq α] {s : «Sort»}
    (e : Expr w s) : Builder α (Register w s) :=
  match e with
  | .bit r => pure r
  | .word r => pure r
  | .literal (s := .bit) b => constant b
  | .literal (s := .word) v => wordConstant v
  | .not a => do let r ← a.compile; negate r
  | .binary op a b => do let l ← a.compile; let r ← b.compile; op.compile l r
  | .ite c a b => do
      let c' ← c.compile; let a' ← a.compile; let b' ← b.compile
      select c' a' b'

end Expr
end FairDivision.Optimization.AIGExpression
