import Mathlib.Data.List.GetD
import Lax109476Proofs.RationalSizeBounds
import Lax109476Proofs.WordSolverSize
import Lax759944Proofs.Encoding
import Mathlib.Tactic

/-!
# Fixed arithmetic descriptions of literal natural-word frames

A frame description is finite syntax fixed with the machine. Its expressions
read a constant-position input cell (zero when absent), the literal input
length, or a natural constant, and use addition, multiplication and truncated
subtraction. A piece emits one computed word or an unchanged input interval.
The only domain restriction is that emitted intervals lie inside the input.

This interface describes tape rearrangements; it does not encode or assume an
arithmetic subroutine. `NaturalWordFrameRAM` supplies the actual reader and
writer, and `NaturalWordFrameTM2` supplies their finite polynomial machine.

-/

set_option autoImplicit false

namespace FairDivision.Optimization.NaturalWordFrame

open Lax759944.BinaryWordEncoding
open Lax109476Proofs.RationalSizeBounds

inductive Expr where
  | cell (index : ℕ)
  | length
  | literal (value : ℕ)
  | add (left right : Expr)
  | mul (left right : Expr)
  | sub (left right : Expr)
  deriving DecidableEq, Repr

/-- Every cell has a meaning, including a missing cell on a short input. -/
def Expr.eval (xs : List ℕ) : Expr → ℕ
  | .cell i => xs.getD i 0
  | .length => xs.length
  | .literal n => n
  | .add e f => e.eval xs + f.eval xs
  | .mul e f => e.eval xs * f.eval xs
  | .sub e f => e.eval xs - f.eval xs

/-- Fixed header space needed for guarded constant-index cell reads. -/
def Expr.capacity : Expr → ℕ
  | .cell i => i + 1
  | .length | .literal _ => 0
  | .add e f | .mul e f | .sub e f => max e.capacity f.capacity

/-- A coefficient for the binary width of every evaluated expression. -/
def Expr.weight : Expr → ℕ
  | .cell _ | .length => 1
  | .literal n => Nat.size n + 1
  | .add e f | .mul e f | .sub e f => e.weight + f.weight + 1

theorem Expr.weight_pos (e : Expr) : 0 < e.weight := by
  cases e <;> simp [Expr.weight] <;> omega

/-- Binary arithmetic bounds reuse the pinned library's addition and product
bounds. In particular no magnitude bound on a literal input cell is assumed. -/
theorem Expr.eval_size_le (xs : List ℕ) (e : Expr) :
    Nat.size (e.eval xs) ≤ e.weight * (bitSize xs + 1) := by
  induction e with
  | cell i =>
      by_cases hi : i < xs.length
      · rw [Expr.eval, List.getD_eq_getElem xs 0 hi]
        have h := Lax109476Proofs.WordSolverSize.member_size_le
          (List.getElem_mem hi)
        simpa [Expr.weight] using h.trans (Nat.le_succ (bitSize xs))
      · simp only [Expr.eval, Expr.weight, one_mul]
        rw [List.getD_eq_default xs 0 (by omega : xs.length ≤ i)]
        simp
  | length =>
      have h := (size_le_self xs.length).trans
        (Lax759944Proofs.Encoding.length_le_bitSize xs)
      simpa [Expr.eval, Expr.weight] using h.trans (Nat.le_succ (bitSize xs))
  | literal n =>
      simp only [Expr.eval, Expr.weight]
      nlinarith
  | add e f ihe ihf =>
      have h := size_add_le (e.eval xs) (f.eval xs)
      simp only [Expr.eval, Expr.weight]
      nlinarith
  | mul e f ihe ihf =>
      have h := size_mul_le (e.eval xs) (f.eval xs)
      simp only [Expr.eval, Expr.weight]
      nlinarith
  | sub e f ihe ihf =>
      have h := Nat.size_le_size (Nat.sub_le (e.eval xs) (f.eval xs))
      simp only [Expr.eval, Expr.weight]
      nlinarith

inductive Piece where
  | emitWord (value : Expr)
  | emitSlice (start count : Expr)
  deriving DecidableEq, Repr

abbrev Plan := List Piece

def Piece.capacity : Piece → ℕ
  | .emitWord e => e.capacity
  | .emitSlice s n => max s.capacity n.capacity

def Piece.weight : Piece → ℕ
  | .emitWord e => e.weight
  | .emitSlice s n => s.weight + n.weight

def Piece.Valid (xs : List ℕ) : Piece → Prop
  | .emitWord _ => True
  | .emitSlice s n => s.eval xs + n.eval xs ≤ xs.length

def Piece.output (xs : List ℕ) : Piece → List ℕ
  | .emitWord e => [e.eval xs]
  | .emitSlice s n => (xs.drop (s.eval xs)).take (n.eval xs)

/-- This is the complete canonical-domain condition. -/
def Valid (xs : List ℕ) (plan : Plan) : Prop :=
  ∀ p ∈ plan, p.Valid xs

def output (plan : Plan) (xs : List ℕ) : List ℕ :=
  plan.flatMap (Piece.output xs)

def capacity (plan : Plan) : ℕ :=
  plan.foldr (fun p h => max p.capacity h) 0

def weight (plan : Plan) : ℕ :=
  1 + (plan.map Piece.weight).sum

abbrev Input (plan : Plan) := {xs : List ℕ // Valid xs plan}

@[simp] theorem valid_nil (xs : List ℕ) : Valid xs [] := by
  simp [Valid]

@[simp] theorem valid_cons (xs : List ℕ) (p : Piece) (plan : Plan) :
    Valid xs (p :: plan) ↔ p.Valid xs ∧ Valid xs plan := by
  simp [Valid]

@[simp] theorem output_nil (xs : List ℕ) : output [] xs = [] := rfl

@[simp] theorem output_cons (p : Piece) (plan : Plan) (xs : List ℕ) :
    output (p :: plan) xs = p.output xs ++ output plan xs := rfl

@[simp] theorem capacity_nil : capacity [] = 0 := rfl

@[simp] theorem capacity_cons (p : Piece) (plan : Plan) :
    capacity (p :: plan) = max p.capacity (capacity plan) := rfl

theorem piece_capacity_le {plan : Plan} {p : Piece} (hp : p ∈ plan) :
    p.capacity ≤ capacity plan := by
  induction plan with
  | nil => simp at hp
  | cons q qs ih =>
      rcases List.mem_cons.mp hp with rfl | hp
      · exact Nat.le_max_left _ _
      · exact (ih hp).trans (Nat.le_max_right _ _)

theorem piece_weight_le {plan : Plan} {p : Piece} (hp : p ∈ plan) :
    p.weight ≤ weight plan := by
  induction plan with
  | nil => simp at hp
  | cons q qs ih =>
      rcases List.mem_cons.mp hp with rfl | hp
      · simp only [weight, List.map_cons, List.sum_cons]
        omega
      · have h := ih hp
        simp only [weight, List.map_cons, List.sum_cons] at *
        omega

theorem weight_pos (plan : Plan) : 0 < weight plan := by
  simp [weight]

theorem Piece.output_length_le (xs : List ℕ) (p : Piece) :
    (p.output xs).length ≤ xs.length + 1 := by
  cases p <;> simp [Piece.output]
  omega

/-- A fixed plan emits at most linearly many literal words, regardless of
large intermediate values used to describe a valid slice. -/
theorem output_length_le (plan : Plan) (xs : List ℕ) :
    (output plan xs).length ≤ plan.length * (xs.length + 1) := by
  induction plan with
  | nil => simp [output]
  | cons p ps ih =>
      have h := p.output_length_le xs
      simp only [output_cons, List.length_append, List.length_cons]
      nlinarith

end FairDivision.Optimization.NaturalWordFrame
