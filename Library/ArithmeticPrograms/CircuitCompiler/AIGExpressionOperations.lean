import ArithmeticPrograms.CircuitCompiler.AIGRawBuilderLemmas

/-! Typed primitive contracts for the existing Std Boolean and bitvector
constructors. The common budget is deliberately loose and independent of
operand values and cache hits. -/

set_option autoImplicit false

namespace FairDivision.Optimization.AIGExpression

open Std.Sat AIGRawBuilder

inductive «Sort» where
  | bit
  | word
  deriving DecidableEq

def Value (w : ℕ) : «Sort» → Type
  | .bit => Bool
  | .word => BitVec w

def Register (w : ℕ) : «Sort» → Type
  | .bit => Wire
  | .word => Word w

def RepresentsValue {α : Type} [Hashable α] [DecidableEq α] {w : ℕ} :
    (s : «Sort») → AIG α → (α → Bool) → Register w s → Value w s → Prop
  | .bit => RepresentsBit
  | .word => Represents

def ValidRegister {α : Type} [Hashable α] [DecidableEq α] {w : ℕ} :
    (s : «Sort») → AIG α → Register w s → Prop
  | .bit => validWire
  | .word => validWord

inductive Binary : «Sort» → «Sort» → «Sort» → Type where
  | and : Binary .bit .bit .bit
  | or : Binary .bit .bit .bit
  | xor : Binary .bit .bit .bit
  | beq : Binary .bit .bit .bit
  | add : Binary .word .word .word
  | sub : Binary .word .word .word
  | mul : Binary .word .word .word
  | eq : Binary .word .word .bit
  | lt : Binary .word .word .bit

def Binary.eval {w : ℕ} {a b c : «Sort»} (op : Binary a b c) :
    Value w a → Value w b → Value w c :=
  match op with
  | .and => fun a b => a && b
  | .or => fun a b => a || b
  | .xor => Bool.xor
  | .beq => fun (a b : Bool) => a == b
  | .add => fun (a b : BitVec w) => a + b
  | .sub => fun (a b : BitVec w) => a - b
  | .mul => fun (a b : BitVec w) => a * b
  | .eq => fun (a b : BitVec w) => a == b
  | .lt => BitVec.ult

def Binary.compile {α : Type} [Hashable α] [DecidableEq α] {w : ℕ}
    {a b c : «Sort»} (op : Binary a b c) :
    Register w a → Register w b → Builder α (Register w c) :=
  match op with
  | .and => conj
  | .or => disj
  | .xor => AIGRawBuilder.xor
  | .beq => AIGRawBuilder.beq
  | .add => AIGRawBuilder.add
  | .sub => AIGRawBuilder.sub
  | .mul => AIGRawBuilder.mul
  | .eq => equal
  | .lt => less

/-- One coarse budget for every actual primitive operator. -/
def primitiveBudget (w : ℕ) : ℕ := 40 * (w + 1) ^ 2

variable {α : Type} [Hashable α] [DecidableEq α] {w : ℕ}

 theorem represents_frame {s : «Sort»} {old new : AIG α}
    (h : AIG.IsPrefix old.decls new.decls) (assign : α → Bool)
    (r : Register w s) (v : Value w s) (hr : RepresentsValue s old assign r v) :
    RepresentsValue s new assign r v := by
  cases s
  · exact bit_frame h assign r v hr
  · exact word_frame h assign r v hr

theorem Binary.«prefix» {a b c : «Sort»} (op : Binary a b c)
    (aig : AIG α) (left : Register w a) (right : Register w b) :
    AIG.IsPrefix aig.decls (op.compile left right aig).2.decls := by
  cases op
  · exact (AIGRawBuilder.booleanBinary_prefix (α := α)
      AIG.mkAndCached aig left right).1
  · exact (AIGRawBuilder.booleanBinary_prefix (α := α)
      AIG.mkOrCached aig left right).1
  · exact (AIGRawBuilder.booleanBinary_prefix (α := α)
      AIG.mkXorCached aig left right).1
  · exact (AIGRawBuilder.booleanBinary_prefix (α := α)
      AIG.mkBEqCached aig left right).1
  · exact (AIGRawBuilder.binaryWord_prefix (α := α) (w := w)
      Std.Tactic.BVDecide.BVExpr.bitblast.blastAdd aig left right).1
  · exact (AIGRawBuilder.binaryWord_prefix (α := α) (w := w)
      Std.Tactic.BVDecide.BVExpr.bitblast.blastSub aig left right).1
  · exact (AIGRawBuilder.binaryWord_prefix (α := α) (w := w)
      Std.Tactic.BVDecide.BVExpr.bitblast.blastMul aig left right).1
  · exact (AIGRawBuilder.wordPredicate_prefix (α := α) (w := w)
      Std.Tactic.BVDecide.BVPred.mkEq aig left right).1
  · exact (AIGRawBuilder.wordPredicate_prefix (α := α) (w := w)
      Std.Tactic.BVDecide.BVPred.mkUlt aig left right).1

theorem Binary.correct {a b c : «Sort»} (op : Binary a b c)
    (aig : AIG α) (assign : α → Bool) (left : Register w a) (right : Register w b)
    (l : Value w a) (r : Value w b)
    (hl : RepresentsValue a aig assign left l) (hr : RepresentsValue b aig assign right r) :
    RepresentsValue c (op.compile left right aig).2 assign (op.compile left right aig).1
      (op.eval l r) := by
  cases op
  · simpa only [Binary.compile, Binary.eval, RepresentsValue] using
      (AIGRawBuilder.conj_correct aig assign left right l r hl hr)
  · simpa only [Binary.compile, Binary.eval, RepresentsValue] using
      (AIGRawBuilder.disj_correct aig assign left right l r hl hr)
  · simpa only [Binary.compile, Binary.eval, RepresentsValue] using
      (AIGRawBuilder.xor_correct aig assign left right l r hl hr)
  · simpa only [Binary.compile, Binary.eval, RepresentsValue] using
      (AIGRawBuilder.beq_correct aig assign left right l r hl hr)
  · simpa only [Binary.compile, Binary.eval, RepresentsValue] using
      (AIGRawBuilder.add_correct aig assign left right l r hl hr)
  · simpa only [Binary.compile, Binary.eval, RepresentsValue] using
      (AIGRawBuilder.sub_correct aig assign left right l r hl hr)
  · simpa only [Binary.compile, Binary.eval, RepresentsValue] using
      (AIGRawBuilder.mul_correct aig assign left right l r hl hr)
  · simpa only [Binary.compile, Binary.eval, RepresentsValue] using
      (AIGRawBuilder.equal_correct aig assign left right l r hl hr)
  · simpa only [Binary.compile, Binary.eval, RepresentsValue] using
      (AIGRawBuilder.less_correct aig assign left right l r hl hr)

theorem Binary.size {a b c : «Sort»} (op : Binary a b c)
    (aig : AIG α) (left : Register w a) (right : Register w b) :
    (op.compile left right aig).2.decls.size ≤ aig.decls.size + primitiveBudget w := by
  have hw : w ≤ (w + 1) ^ 2 := by nlinarith
  have hpow : 1 ≤ (w + 1) ^ 2 :=
    Nat.one_le_pow 2 (w + 1) (Nat.succ_pos w)
  have h1 : 3 ≤ primitiveBudget w := by
    unfold primitiveBudget
    omega
  cases op
  · exact (StdBitblastNodeBounds.mkAnd_size aig
      ⟨readRef aig left, readRef aig right⟩).trans
      (Nat.add_le_add_left (by omega : 1 ≤ primitiveBudget w) aig.decls.size)
  · exact (StdBitblastNodeBounds.mkOr_size aig
      ⟨readRef aig left, readRef aig right⟩).trans
      (Nat.add_le_add_left (by omega : 1 ≤ primitiveBudget w) aig.decls.size)
  · exact (StdBitblastNodeBounds.mkXor_size aig
      ⟨readRef aig left, readRef aig right⟩).trans
      (Nat.add_le_add_left h1 aig.decls.size)
  · exact (StdBitblastNodeBounds.mkBEq_size aig
      ⟨readRef aig left, readRef aig right⟩).trans
      (Nat.add_le_add_left h1 aig.decls.size)
  · exact (AIGRawBuilder.add_size aig left right).trans
      (show aig.decls.size + 12 * w ≤ aig.decls.size + primitiveBudget w by
        unfold primitiveBudget
        nlinarith)
  · exact (AIGRawBuilder.sub_size aig left right).trans
      (show aig.decls.size + 24 * w ≤ aig.decls.size + primitiveBudget w by
        unfold primitiveBudget
        nlinarith)
  · exact (AIGRawBuilder.mul_size aig left right).trans
      (show aig.decls.size + 20 * (w + 1) ^ 2 ≤
          aig.decls.size + primitiveBudget w by
        unfold primitiveBudget
        nlinarith)
  · exact (AIGRawBuilder.equal_size aig left right).trans
      (show aig.decls.size + 4 * w ≤ aig.decls.size + primitiveBudget w by
        unfold primitiveBudget
        nlinarith)
  · exact (AIGRawBuilder.less_size aig left right).trans
      (show aig.decls.size + 6 * w ≤ aig.decls.size + primitiveBudget w by
        unfold primitiveBudget
        nlinarith)

def select {s : «Sort»} (condition : Wire) :
    Register w s → Register w s → Builder α (Register w s) :=
  match s with
  | .bit => conditional condition
  | .word => wordConditional condition

theorem select_prefix {s : «Sort»} (aig : AIG α) (condition : Wire)
    (left right : Register w s) :
    AIG.IsPrefix aig.decls (select condition left right aig).2.decls := by
  cases s
  · exact (conditional_prefix _ _ _ _).1
  · exact (wordConditional_prefix _ _ _ _).1

theorem select_correct {s : «Sort»} (aig : AIG α) (assign : α → Bool)
    (condition : Wire) (left right : Register w s) (c : Bool) (l r : Value w s)
    (hc : RepresentsBit aig assign condition c)
    (hl : RepresentsValue s aig assign left l) (hr : RepresentsValue s aig assign right r) :
    RepresentsValue s (select condition left right aig).2 assign
      (select condition left right aig).1 (if c then l else r) := by
  cases s
  · exact conditional_correct _ _ _ _ _ _ _ _ hc hl hr
  · exact wordConditional_correct _ _ _ _ _ _ _ _ hc hl hr

theorem select_size {s : «Sort»} (aig : AIG α) (condition : Wire)
    (left right : Register w s) :
    (select condition left right aig).2.decls.size ≤ aig.decls.size + primitiveBudget w := by
  have hw : w ≤ (w + 1) ^ 2 := by nlinarith
  have hpow : 1 ≤ (w + 1) ^ 2 :=
    Nat.one_le_pow 2 (w + 1) (Nat.succ_pos w)
  have h1 : 3 ≤ primitiveBudget w := by
    unfold primitiveBudget
    omega
  cases s
  · simpa only [select, AIGRawBuilder.conditional] using
      (StdBitblastNodeBounds.mkIf_size aig
        ⟨readRef aig condition, readRef aig left, readRef aig right⟩).trans
        (Nat.add_le_add_left h1 aig.decls.size)
  · simpa only [select] using
      (AIGRawBuilder.wordConditional_size aig condition left right).trans
        (show aig.decls.size + 3 * w ≤ aig.decls.size + primitiveBudget w by
          unfold primitiveBudget
          omega)

end FairDivision.Optimization.AIGExpression
