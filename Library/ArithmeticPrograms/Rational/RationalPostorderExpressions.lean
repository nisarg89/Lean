import Lax109476Proofs.RationalArithmeticBounds
import Lax109476.RationalEncoding
import Mathlib.Tactic
import Mathlib.Data.List.GetD

/-!
# Exact rational postorder expressions for zero and basis evaluations

This is a rational evaluator syntax, not a Boolean circuit constructor.
Every expression occurrence is emitted once, with absolute references to
its earlier result cells. Variable instructions read the zero vector or a
single designated basis coordinate. The height bound is exponential only
in tree size, so its binary length is linear in the written expression.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.RationalPostorderExpressions

open Lax109476Proofs.RationalArithmeticBounds

inductive Expr where
  | literal (q : ℚ)
  | «variable» (j : ℕ)
  | neg (a : Expr)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  deriving DecidableEq

inductive Instruction where
  | literal (q : ℚ)
  | «variable» (j : ℕ)
  | neg (a : ℕ)
  | add (a b : ℕ)
  | sub (a b : ℕ)
  | mul (a b : ℕ)
  deriving DecidableEq

/-- Zero has code 0; basis coordinate j has code 1+j. -/
def variableValue (basis j : ℕ) : ℚ := if basis = j+1 then 1 else 0

def Expr.eval (basis : ℕ) : Expr → ℚ
  | .literal q => q
  | .variable j => variableValue basis j
  | .neg a => -a.eval basis
  | .add a b => a.eval basis+b.eval basis
  | .sub a b => a.eval basis-b.eval basis
  | .mul a b => a.eval basis*b.eval basis

def Expr.size : Expr → ℕ
  | .literal _ | .variable _ => 1
  | .neg a => a.size+1
  | .add a b | .sub a b | .mul a b => a.size+b.size+1

@[simp] theorem Expr.size_pos (e : Expr) : 0 < e.size := by cases e <;> simp [Expr.size] <;> omega

/-- Actual absolute earlier-cell instruction stream. -/
def Expr.instructions (start : ℕ) : Expr → List Instruction
  | .literal q => [.literal q]
  | .variable j => [.variable j]
  | .neg a => a.instructions start ++ [.neg (start+a.size-1)]
  | .add a b => a.instructions start ++ b.instructions (start+a.size) ++
      [.add (start+a.size-1) (start+a.size+b.size-1)]
  | .sub a b => a.instructions start ++ b.instructions (start+a.size) ++
      [.sub (start+a.size-1) (start+a.size+b.size-1)]
  | .mul a b => a.instructions start ++ b.instructions (start+a.size) ++
      [.mul (start+a.size-1) (start+a.size+b.size-1)]

@[simp] theorem Expr.instructions_length (e : Expr) (start : ℕ) :
    (e.instructions start).length = e.size := by induction e generalizing start <;> simp_all [Expr.instructions,Expr.size,Nat.add_assoc]

def Instruction.eval (basis : ℕ) (registers : List ℚ) : Instruction → ℚ
  | .literal q => q
  | .variable j => variableValue basis j
  | .neg a => -registers.getD a 0
  | .add a b => registers.getD a 0+registers.getD b 0
  | .sub a b => registers.getD a 0-registers.getD b 0
  | .mul a b => registers.getD a 0*registers.getD b 0

def execute (basis : ℕ) (ops : List Instruction) (registers : List ℚ) : List ℚ :=
  ops.foldl (fun rs op => rs++[op.eval basis rs]) registers

@[simp] theorem execute_nil (basis : ℕ) (rs : List ℚ) : execute basis [] rs = rs := rfl
@[simp] theorem execute_append (basis : ℕ) (a b : List Instruction) (rs : List ℚ) :
    execute basis (a++b) rs = execute basis b (execute basis a rs) := by simp [execute,List.foldl_append]

@[simp] theorem execute_length (basis : ℕ) (ops : List Instruction) (rs : List ℚ) :
    (execute basis ops rs).length = rs.length+ops.length := by
  induction ops generalizing rs with
  | nil => simp
  | cons op ops ih => simpa [execute,List.foldl_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (rs++[op.eval basis rs])

/-- Every partial result written by the postorder traversal. -/
def Expr.values (basis : ℕ) : Expr → List ℚ
  | .literal q => [q]
  | .variable j => [variableValue basis j]
  | .neg a => a.values basis++[-a.eval basis]
  | .add a b => a.values basis++b.values basis++[a.eval basis+b.eval basis]
  | .sub a b => a.values basis++b.values basis++[a.eval basis-b.eval basis]
  | .mul a b => a.values basis++b.values basis++[a.eval basis*b.eval basis]

@[simp] theorem Expr.values_length (e : Expr) (basis : ℕ) : (e.values basis).length = e.size := by
  induction e <;> simp_all [Expr.values,Expr.size,Nat.add_assoc]

@[simp] theorem Expr.values_last (e : Expr) (basis : ℕ) :
    (e.values basis).getD (e.size-1) 0 = e.eval basis := by
  cases e <;>
    simp only [Expr.values, Expr.size, Expr.eval] <;>
    simp [List.getD_append_right, Nat.add_assoc]

/-- Appending the written values places this expression's result at its absolute cell. -/
theorem Expr.values_result_after (e : Expr) (basis : ℕ) (rs : List ℚ) :
    (rs ++ e.values basis).getD (rs.length + e.size - 1) 0 = e.eval basis := by
  rw [List.getD_append_right _ _ _ _ (by have hp := e.size_pos; omega)]
  rw [show rs.length + e.size - 1 - rs.length = e.size - 1 by omega]
  exact e.values_last basis

/-- The actual instruction interpreter writes exactly the expression's
postorder values, retaining every existing register unchanged. -/
theorem Expr.execute_instructions (e : Expr) (basis : ℕ) (rs : List ℚ) :
    execute basis (e.instructions rs.length) rs = rs++e.values basis := by
  induction e generalizing rs with
  | literal q => simp [Expr.instructions,execute,Instruction.eval,Expr.values]
  | «variable» j => simp [Expr.instructions,execute,Instruction.eval,Expr.values]
  | neg a ih =>
      rw [Expr.instructions,execute_append,ih]
      have hLookup := a.values_result_after basis rs
      simp only [execute, List.foldl_cons, List.foldl_nil, Instruction.eval,
        hLookup, Expr.values, List.append_assoc]
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb =>
      rw [Expr.instructions,execute_append,execute_append,iha]
      have hStart : rs.length+a.size = (rs++a.values basis).length := by simp
      rw [hStart,ihb]
      have hLeft : ((rs ++ a.values basis) ++ b.values basis).getD
          (rs.length + a.size - 1) 0 = a.eval basis := by
        have hIndex : rs.length + a.size - 1 < (rs ++ a.values basis).length := by
          simp only [List.length_append, Expr.values_length]
          have hp := a.size_pos
          omega
        rw [List.getD_append _ _ _ _ hIndex]
        exact a.values_result_after basis rs
      have hRight : ((rs ++ a.values basis) ++ b.values basis).getD
          (rs.length + a.size + b.size - 1) 0 = b.eval basis := by
        simpa only [List.length_append, Expr.values_length] using
          b.values_result_after basis (rs ++ a.values basis)
      simp only [execute, List.foldl_cons, List.foldl_nil, Instruction.eval,
        List.length_append, Expr.values_length]
      rw [hLeft, hRight]
      simp only [Expr.values, List.append_assoc]

/-- The result cell contains the exact rational evaluation. -/
theorem Expr.result_correct (e : Expr) (basis : ℕ) (rs : List ℚ) :
    (execute basis (e.instructions rs.length) rs).getD (rs.length+e.size-1) 0 = e.eval basis := by
  rw [e.execute_instructions]
  exact e.values_result_after basis rs

def Expr.LiteralsBounded (H : ℕ) : Expr → Prop
  | .literal q => Height q H
  | .variable _ => True
  | .neg a => a.LiteralsBounded H
  | .add a b | .sub a b | .mul a b => a.LiteralsBounded H ∧ b.LiteralsBounded H

/-- Literal-height weakening, independent of the selected basis. -/
theorem Expr.literalsBounded_mono {e : Expr} {H K : ℕ}
    (h : e.LiteralsBounded H) (hHK : H≤K) : e.LiteralsBounded K := by
  induction e with
  | literal q => exact height_mono q h hHK
  | «variable» j => trivial
  | neg a ih => exact ih h
  | add a b ha hb | sub a b ha hb | mul a b ha hb => exact ⟨ha h.1,hb h.2⟩

/-- A two-or-larger base pays the sum numerator's factor two. -/
def heightBase (H : ℕ) : ℕ := 2*max H 1

theorem heightBase_two_le (H : ℕ) : 2 ≤ heightBase H := by unfold heightBase; omega

theorem Expr.eval_height (e : Expr) (basis H : ℕ) (h : e.LiteralsBounded H) :
    Height (e.eval basis) (heightBase H ^ e.size) := by
  induction e with
  | literal q =>
      simpa [Expr.eval,Expr.size] using height_mono q h (by unfold heightBase; omega)
  | «variable» j =>
      by_cases hb : basis=j+1
      · simp [Expr.eval,variableValue,hb,Height,Expr.size,heightBase]; omega
      · simp [Expr.eval,variableValue,hb,Height,Expr.size,heightBase]; omega
  | neg a ih =>
      have ha := height_neg _ _ (ih h)
      exact height_mono _ ha (Nat.pow_le_pow_right (by have h:=heightBase_two_le H; omega) (by simp [Expr.size]))
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb =>
      have ha := iha h.1
      have hb := ihb h.2
      have hCap : 2 * heightBase H ^ a.size * heightBase H ^ b.size ≤
          heightBase H ^ (a.size + b.size + 1) := by
        calc
          _ = (heightBase H ^ a.size * heightBase H ^ b.size) * 2 := by ring
          _ ≤ (heightBase H ^ a.size * heightBase H ^ b.size) * heightBase H :=
            Nat.mul_le_mul_left _ (heightBase_two_le H)
          _ = _ := by rw [pow_add, pow_add, pow_one]
      first
      | exact height_mono _ (height_add _ _ _ _ ha hb) hCap
      | exact height_mono _ (height_sub _ _ _ _ ha hb) hCap
      | exact height_mono _ (height_mul _ _ _ _ ha hb) (le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))) hCap)

/-- Every actual intermediate result obeys the same whole-tree envelope. -/
theorem Expr.values_height (e : Expr) (basis H : ℕ) (h : e.LiteralsBounded H) :
    ∀ q ∈ e.values basis, Height q (heightBase H ^ e.size) := by
  have hEval := e.eval_height basis H h
  induction e with
  | literal q =>
      intro r hr
      have hrq : r = q := by simpa only [Expr.values, List.mem_singleton] using hr
      subst r
      exact hEval
  | «variable» j =>
      intro r hr
      have hrq : r = variableValue basis j := by
        simpa only [Expr.values, List.mem_singleton] using hr
      subst r
      exact hEval
  | neg a ih =>
      intro q hq
      simp only [Expr.values,List.mem_append,List.mem_singleton] at hq
      rcases hq with hq | rfl
      · exact height_mono q (ih h (a.eval_height basis H h) q hq) (Nat.pow_le_pow_right (by have h:=heightBase_two_le H; omega) (by simp [Expr.size]))
      · exact hEval
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb =>
      intro q hq
      simp only [Expr.values,List.mem_append,List.mem_singleton] at hq
      rcases hq with (hq | hq) | rfl
      · exact height_mono q (iha h.1 (a.eval_height basis H h.1) q hq) (Nat.pow_le_pow_right (by have h:=heightBase_two_le H; omega) (by simp [Expr.size]; omega))
      · exact height_mono q (ihb h.2 (b.eval_height basis H h.2) q hq) (Nat.pow_le_pow_right (by have h:=heightBase_two_le H; omega) (by simp [Expr.size]; omega))
      · exact hEval

end FairDivision.Optimization.RationalPostorderExpressions
