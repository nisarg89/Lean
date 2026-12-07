import ArithmeticPrograms.Rational.RationalPostorderExpressions
import ArithmeticPrograms.WordPrograms.FixedBlockWordSlices
import Lax109476.RationalEncoding
import Lax109476Proofs.WordDecoding

/-!
# Literal six-word instructions for actual rational evaluation

Instruction rows are `[tag,left,right,sign,numerator,denominator]`.
Unused rational fields encode zero. A literal uses its canonical reduced
triple. All arithmetic references point to earlier result registers.
The table has fixed record width, so the RAM evaluator reads no recursive
Lean value and performs no syntactic expansion during execution.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.RationalPostorderExpressions

open Lax109476.RationalEncoding

/-- Canonical literal field order agrees with the upstream rational codec. -/
def Instruction.words : Instruction → List ℕ
  | .literal q => [0,0,0] ++ encodeRational q
  | .variable j => [1,j,0,0,0,1]
  | .neg a => [2,a,0,0,0,1]
  | .add a b => [3,a,b,0,0,1]
  | .sub a b => [4,a,b,0,0,1]
  | .mul a b => [5,a,b,0,0,1]

@[simp] theorem Instruction.words_length (op : Instruction) : op.words.length = 6 := by
  cases op <;> simp [Instruction.words,encodeRational]

def code (ops : List Instruction) : List ℕ := ops.flatMap Instruction.words

def Instruction.Scoped (before : ℕ) : Instruction → Prop
  | .literal _ | .variable _ => True
  | .neg a => a < before
  | .add a b | .sub a b | .mul a b => a < before ∧ b < before

def Scoped (start : ℕ) (ops : List Instruction) : Prop :=
  ∀ i : Fin ops.length, (ops[i]).Scoped (start+i.val)

theorem Scoped.append (a b : List Instruction) (start : ℕ)
    (ha : Scoped start a) (hb : Scoped (start+a.length) b) : Scoped start (a++b) := by
  intro i
  by_cases hi : i.val < a.length
  · simpa [List.getElem_append,hi] using ha ⟨i.val,hi⟩
  · have hj : i.val-a.length < b.length := by have h:=i.isLt; simp only [List.length_append] at h; omega
    simpa [List.getElem_append,hi,show start+i.val=start+a.length+(i.val-a.length) by omega]
      using hb ⟨i.val-a.length,hj⟩

theorem Expr.instructions_scoped (e : Expr) (start : ℕ) : Scoped start (e.instructions start) := by
  induction e generalizing start with
  | literal q | «variable» j =>
      intro index
      rcases index with ⟨i, hi⟩
      have hi0 : i = 0 := by
        have hBound : i < 1 := by
          simpa only [Expr.instructions, List.length_cons, List.length_nil] using hi
        omega
      subst i
      simp [Expr.instructions, Instruction.Scoped]
  | neg a ih =>
      apply Scoped.append _ _ _ (ih start)
      intro i
      have hi0 : i.val=0 := by simpa using i.isLt
      simp [Expr.instructions_length,hi0,Instruction.Scoped]
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb =>
      apply Scoped.append
      · exact Scoped.append _ _ _ (iha start) (by simpa using ihb (start+a.size))
      · intro i
        have hi0 : i.val=0 := by simpa using i.isLt
        simp [Expr.instructions_length,hi0,Instruction.Scoped]
        have ha:=a.size_pos
        have hb:=b.size_pos
        omega

/-- A scoped instruction never reads padding after the already written
prefix, so a full preallocated register bank evaluates identically. -/
theorem Instruction.eval_padding (op : Instruction) (basis : ℕ)
    («prefix» padding : List ℚ) (h : op.Scoped «prefix».length) :
    op.eval basis («prefix»++padding) = op.eval basis «prefix» := by
  cases op with
  | literal q => rfl
  | «variable» j => rfl
  | neg a =>
      change a < «prefix».length at h
      simp only [Instruction.eval, List.getD_append _ _ _ _ h]
  | add a b | sub a b | mul a b =>
      change a < «prefix».length ∧ b < «prefix».length at h
      simp only [Instruction.eval, List.getD_append _ _ _ _ h.1,
        List.getD_append _ _ _ _ h.2]

/-- Exact fixed-record lookup; the row cursor never consults a different
instruction even when literal natural fields are numerically large. -/
theorem code_field (ops : List Instruction) (i : Fin ops.length) (j : Fin 6) :
    (code ops).getD (6*i.val+j.val) 0 = (ops[i]).words.getD j.val 0 := by
  simpa only [code, Nat.default_eq_zero] using
    FairDivision.Optimization.FixedBlockWordSlices.flatMap_field
      ops Instruction.words 6 (fun op _ => op.words_length) i j

@[simp] theorem code_length (ops : List Instruction) : (code ops).length = 6*ops.length := by
  simpa only [code] using
    FairDivision.Optimization.FixedBlockWordSlices.flatMap_length
      ops Instruction.words 6 (fun op _ => op.words_length)

/-- Existing values plus zero initialization of the unused result suffix. -/
def filled (values : List ℚ) (count : ℕ) : List ℚ := values++List.replicate (count-values.length) 0

@[simp] theorem filled_length (values : List ℚ) (count : ℕ) (h : values.length ≤ count) :
    (filled values count).length = count := by simp [filled]; omega

theorem filled_store (values : List ℚ) (count : ℕ) (q : ℚ) (h : values.length < count) :
    (filled values count).set values.length q = filled (values++[q]) count := by
  have hCount : count-values.length = (count-(values.length+1))+1 := by omega
  rw [filled, List.set_append_right _ _ (le_refl values.length), Nat.sub_self,
    hCount, List.replicate_succ, List.set_cons_zero]
  simp only [filled, List.length_append, List.length_singleton,
    List.append_assoc, List.singleton_append]

/-- Natural source for an evaluator call. Registers are implicit zeroes;
no previous computed numerical values are smuggled into the input. -/
def inputWords (basis : ℕ) (ops : List Instruction) : List ℕ := [basis,ops.length]++code ops

/-- Literal-tree specialization used by the local affine row constructor. -/
def Expr.inputWords (e : Expr) (basis : ℕ) : List ℕ :=
  FairDivision.Optimization.RationalPostorderExpressions.inputWords basis (e.instructions 0)

end FairDivision.Optimization.RationalPostorderExpressions
