import ArithmeticPrograms.Rational.RationalWordComparison
import ArithmeticPrograms.CircuitCompiler.AIGExpressionEvaluation

/-!
# Literal circuit macros for raw rational arithmetic

Each macro is a fixed finite expression over the imported Std bit-blasters.
The three fields are compiled successively into the same actual AIG. Old
registers are preserved as literal addresses. No rational evaluator is used
inside the circuit constructor.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.RationalAIGMacros

open Std.Sat AIGRawBuilder AIGExpression RationalCircuitProgram RationalWordFraction


structure FractionRegister (w : ℕ) where
  negative : Wire
  numerator : Word w
  denominator : Word w

structure FractionExpr (w : ℕ) where
  negative : Expr w .bit
  numerator : Expr w .word
  denominator : Expr w .word

variable {w : ℕ}

def FractionExpr.atom (r : FractionRegister w) : FractionExpr w :=
  ⟨.bit r.negative, .word r.numerator, .word r.denominator⟩

def FractionExpr.literal (a : WordFraction w) : FractionExpr w :=
  ⟨.literal a.negative, .literal a.numerator, .literal a.denominator⟩

def FractionExpr.eval (e : FractionExpr w) (bits : Wire → Bool)
    (words : Word w → BitVec w) : WordFraction w :=
  ⟨e.negative.eval bits words, e.numerator.eval bits words, e.denominator.eval bits words⟩

def FractionExpr.size (e : FractionExpr w) : ℕ :=
  e.negative.size + e.numerator.size + e.denominator.size

def FractionExpr.negate (a : FractionExpr w) : FractionExpr w :=
  { a with negative := .not a.negative }

def FractionExpr.select (c : Expr w .bit) (a b : FractionExpr w) : FractionExpr w :=
  ⟨.ite c a.negative b.negative, .ite c a.numerator b.numerator,
    .ite c a.denominator b.denominator⟩

def FractionExpr.ofBool (c : Expr w .bit) : FractionExpr w :=
  ⟨.literal false, .ite c (.literal (1 : BitVec w)) (.literal (0 : BitVec w)), .literal (1 : BitVec w)⟩

def FractionExpr.truth (a : FractionExpr w) : Expr w .bit :=
  .not (.eq a.numerator (.literal (0 : BitVec w)))

def FractionExpr.add (a b : FractionExpr w) : FractionExpr w :=
  let A := Expr.mul a.numerator b.denominator
  let B := Expr.mul b.numerator a.denominator
  let same := Expr.beq a.negative b.negative
  let smaller := Expr.lt A B
  ⟨.ite same a.negative (.ite smaller b.negative a.negative),
    .ite same (.add A B) (.ite smaller (.sub B A) (.sub A B)),
    .mul a.denominator b.denominator⟩

def FractionExpr.sub (a b : FractionExpr w) : FractionExpr w := a.add b.negate

def FractionExpr.mul (a b : FractionExpr w) : FractionExpr w :=
  ⟨.xor a.negative b.negative, .mul a.numerator b.numerator,
    .mul a.denominator b.denominator⟩

def FractionExpr.div (a b : FractionExpr w) : FractionExpr w :=
  .select (.eq b.numerator (.literal (0 : BitVec w))) (.literal RationalWordFraction.zero)
    ⟨.xor a.negative b.negative, .mul a.numerator b.denominator,
      .mul a.denominator b.numerator⟩

def FractionExpr.leq (a b : FractionExpr w) : Expr w .bit :=
  let A := Expr.mul a.numerator b.denominator
  let B := Expr.mul b.numerator a.denominator
  .ite (.beq a.negative b.negative)
    (.ite a.negative (.not (.lt A B)) (.not (.lt B A)))
    (.ite a.negative (.literal true) (.and (.eq A (.literal (0 : BitVec w))) (.eq B (.literal (0 : BitVec w)))))

def FractionExpr.less (a b : FractionExpr w) : Expr w .bit :=
  let A := Expr.mul a.numerator b.denominator
  let B := Expr.mul b.numerator a.denominator
  .ite (.beq a.negative b.negative)
    (.ite a.negative (.lt B A) (.lt A B))
    (.ite a.negative (.not (.and (.eq A (.literal (0 : BitVec w))) (.eq B (.literal (0 : BitVec w))))) (.literal false))

def FractionExpr.equal (a b : FractionExpr w) : Expr w .bit := .and (a.leq b) (b.leq a)
def FractionExpr.maximum (a b : FractionExpr w) : FractionExpr w := .select (a.leq b) b a
def FractionExpr.minimum (a b : FractionExpr w) : FractionExpr w := .select (a.leq b) a b

@[simp] theorem eval_literal (a : WordFraction w) (bits : Wire → Bool)
    (words : Word w → BitVec w) : (FractionExpr.literal a).eval bits words = a := rfl

@[simp] theorem eval_negate (a : FractionExpr w) (bits : Wire → Bool)
    (words : Word w → BitVec w) : a.negate.eval bits words =
      RationalWordFraction.negate (a.eval bits words) := rfl

@[simp] theorem eval_select (c : Expr w .bit) (a b : FractionExpr w)
    (bits : Wire → Bool) (words : Word w → BitVec w) :
    (FractionExpr.select c a b).eval bits words =
      RationalWordFraction.select (c.eval bits words) (a.eval bits words) (b.eval bits words) := by
  cases hc : c.eval bits words <;>
    simp [FractionExpr.select,FractionExpr.eval,Expr.eval,hc,RationalWordFraction.select]

@[simp] theorem eval_ofBool (c : Expr w .bit) (bits : Wire → Bool)
    (words : Word w → BitVec w) : (FractionExpr.ofBool c).eval bits words =
      RationalWordFraction.ofBool (c.eval bits words) := by
  cases hc : c.eval bits words <;>
    simp [FractionExpr.ofBool,FractionExpr.eval,Expr.eval,hc,
      RationalWordFraction.ofBool,RationalWordFraction.one,RationalWordFraction.zero] <;> rfl

@[simp] theorem eval_truth (a : FractionExpr w) (bits : Wire → Bool)
    (words : Word w → BitVec w) : a.truth.eval bits words =
      RationalWordFraction.truth (a.eval bits words) := rfl

@[simp] theorem eval_add (a b : FractionExpr w) (bits : Wire → Bool)
    (words : Word w → BitVec w) : (a.add b).eval bits words =
      RationalWordFraction.add (a.eval bits words) (b.eval bits words) := by
  let A := (a.eval bits words).numerator * (b.eval bits words).denominator
  let B := (b.eval bits words).numerator * (a.eval bits words).denominator
  cases hs : ((a.eval bits words).negative == (b.eval bits words).negative) <;>
    cases ht : BitVec.ult A B <;>
    simp only [A,B,FractionExpr.eval] at ht hs <;>
    simp [hs,ht,FractionExpr.add,RationalWordFraction.add,FractionExpr.eval,Expr.eval,Binary.eval] <;> rfl

@[simp] theorem eval_sub (a b : FractionExpr w) (bits : Wire → Bool)
    (words : Word w → BitVec w) : (a.sub b).eval bits words =
      RationalWordFraction.sub (a.eval bits words) (b.eval bits words) := by
  simp only [FractionExpr.sub, eval_add, eval_negate,RationalWordFraction.sub]

@[simp] theorem eval_mul (a b : FractionExpr w) (bits : Wire → Bool)
    (words : Word w → BitVec w) : (a.mul b).eval bits words =
      RationalWordFraction.mul (a.eval bits words) (b.eval bits words) := rfl

@[simp] theorem eval_div (a b : FractionExpr w) (bits : Wire → Bool)
    (words : Word w → BitVec w) : (a.div b).eval bits words =
      RationalWordFraction.div (a.eval bits words) (b.eval bits words) := by
  simp only [FractionExpr.div, eval_select, eval_literal, Expr.eval, Binary.eval,
    RationalWordFraction.div, RationalWordFraction.select]
  congr 1

@[simp] theorem eval_leq (a b : FractionExpr w) (bits : Wire → Bool)
    (words : Word w → BitVec w) : (a.leq b).eval bits words =
      RationalWordFraction.leq (a.eval bits words) (b.eval bits words) := by
  cases ha : (a.negative.eval bits words : Bool) <;> cases hb : (b.negative.eval bits words : Bool) <;>
    simp [ha,hb,FractionExpr.leq,RationalWordFraction.leq,FractionExpr.eval,Expr.eval,Binary.eval,Bool.cond_eq_ite] <;> rfl

@[simp] theorem eval_less (a b : FractionExpr w) (bits : Wire → Bool)
    (words : Word w → BitVec w) : (a.less b).eval bits words =
      RationalWordFraction.less (a.eval bits words) (b.eval bits words) := by
  cases ha : (a.negative.eval bits words : Bool) <;> cases hb : (b.negative.eval bits words : Bool) <;>
    simp [ha,hb,FractionExpr.less,RationalWordFraction.less,FractionExpr.eval,Expr.eval,Binary.eval,Bool.cond_eq_ite] <;> rfl

@[simp] theorem eval_equal (a b : FractionExpr w) (bits : Wire → Bool)
    (words : Word w → BitVec w) : (a.equal b).eval bits words =
      RationalWordFraction.equal (a.eval bits words) (b.eval bits words) := by
  change ((a.leq b).eval bits words && (b.leq a).eval bits words) = _
  rw [eval_leq,eval_leq]
  rfl

@[simp] theorem eval_maximum (a b : FractionExpr w) (bits : Wire → Bool)
    (words : Word w → BitVec w) : (a.maximum b).eval bits words =
      RationalWordFraction.maximum (a.eval bits words) (b.eval bits words) := by
  simp [FractionExpr.maximum, RationalWordFraction.maximum]

@[simp] theorem eval_minimum (a b : FractionExpr w) (bits : Wire → Bool)
    (words : Word w → BitVec w) : (a.minimum b).eval bits words =
      RationalWordFraction.minimum (a.eval bits words) (b.eval bits words) := by
  simp [FractionExpr.minimum, RationalWordFraction.minimum]

variable {α : Type} [Hashable α] [DecidableEq α]

def RepresentsFraction (aig : AIG α) (assign : α → Bool)
    (r : FractionRegister w) (a : WordFraction w) : Prop :=
  RepresentsBit aig assign r.negative a.negative ∧
  Represents aig assign r.numerator a.numerator ∧
  Represents aig assign r.denominator a.denominator

def FractionExpr.Reads (e : FractionExpr w) (aig : AIG α) (assign : α → Bool)
    (bits : Wire → Bool) (words : Word w → BitVec w) : Prop :=
  e.negative.Reads aig assign bits words ∧ e.numerator.Reads aig assign bits words ∧
    e.denominator.Reads aig assign bits words

def FractionExpr.compile (e : FractionExpr w) : Builder α (FractionRegister w) := do
  let s ← e.negative.compile
  let n ← e.numerator.compile
  let d ← e.denominator.compile
  pure ⟨s, n, d⟩

theorem fraction_frame {old new : AIG α} (h : AIG.IsPrefix old.decls new.decls)
    (assign : α → Bool) (r : FractionRegister w) (a : WordFraction w)
    (hr : RepresentsFraction old assign r a) : RepresentsFraction new assign r a :=
  ⟨bit_frame h assign _ _ hr.1, word_frame h assign _ _ hr.2.1,
    word_frame h assign _ _ hr.2.2⟩

theorem FractionExpr.compile_prefix (e : FractionExpr w) (aig : AIG α) :
    AIG.IsPrefix aig.decls (e.compile aig).2.decls := by
  let s := e.negative.compile aig
  let n := e.numerator.compile s.2
  let d := e.denominator.compile n.2
  change AIG.IsPrefix aig.decls d.2.decls
  exact prefix_trans (prefix_trans (e.negative.compile_prefix aig)
    (e.numerator.compile_prefix s.2)) (e.denominator.compile_prefix n.2)

theorem FractionExpr.compile_size (e : FractionExpr w) (aig : AIG α) :
    (e.compile aig).2.decls.size ≤ aig.decls.size + primitiveBudget w * e.size := by
  let s := e.negative.compile aig
  let n := e.numerator.compile s.2
  let d := e.denominator.compile n.2
  have hs := e.negative.compile_size aig
  have hn := e.numerator.compile_size s.2
  have hd := e.denominator.compile_size n.2
  change d.2.decls.size ≤ _
  change s.2.decls.size ≤ _ at hs
  change n.2.decls.size ≤ _ at hn
  change d.2.decls.size ≤ _ at hd
  simp only [FractionExpr.size]
  nlinarith

theorem FractionExpr.compile_correct (e : FractionExpr w) (aig : AIG α)
    (assign : α → Bool) (bits : Wire → Bool) (words : Word w → BitVec w)
    (he : e.Reads aig assign bits words) :
    RepresentsFraction (e.compile aig).2 assign (e.compile aig).1 (e.eval bits words) := by
  let s := e.negative.compile aig
  let n := e.numerator.compile s.2
  let d := e.denominator.compile n.2
  have hs := e.negative.compile_correct aig assign bits words he.1
  have hn := e.numerator.compile_correct s.2 assign bits words
    (e.numerator.reads_frame (e.negative.compile_prefix aig) assign bits words he.2.1)
  have hd := e.denominator.compile_correct n.2 assign bits words
    (e.denominator.reads_frame (prefix_trans (e.negative.compile_prefix aig)
      (e.numerator.compile_prefix s.2)) assign bits words he.2.2)
  change RepresentsFraction d.2 assign ⟨s.1, n.1, d.1⟩ _
  exact ⟨bit_frame (prefix_trans (e.numerator.compile_prefix s.2)
      (e.denominator.compile_prefix n.2)) assign _ _ hs,
    word_frame (e.denominator.compile_prefix n.2) assign _ _ hn, hd⟩

end FairDivision.Optimization.RationalAIGMacros
