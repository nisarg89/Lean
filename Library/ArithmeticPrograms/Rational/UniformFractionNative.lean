import ArithmeticPrograms.Rational.UniformFractionCorrectness

/-!
# Literal uniform arithmetic templates agree with native fraction macros

This is a construction agreement statement. In particular the literal sign
is a constant fanin in the table and a literal Boolean in the native syntax;
both compile to exactly the same existing reference without adding a node.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformFractionTemplate

open Complexity Std.Sat AIGRawBuilder AIGExpression RationalAIGMacros RationalWordFraction
open UniformCompilerTemplate UniformNatTable

variable {K U : ℕ}

def dataRegister (data : Word) (operand : ℕ) : FractionRegister U :=
  let start := 4 + operand * (1 + 2 * U)
  ⟨.ofRaw (slot data start), fun i => .ofRaw (slot data (start + 1 + i.val)),
    fun i => .ofRaw (slot data (start + 1 + U + i.val))⟩

def dataLiteral (U : ℕ) (data : Word) : WordFraction U :=
  ⟨decide (slot data 1 = 1), BitVec.ofNat U (slot data 2), BitVec.ofNat U (slot data 3)⟩

def dataCall (data : Word) : Wire := .ofRaw (slot data 1)

@[simp] theorem native_atom (i : ℕ) (data : Word) (hU : wordWidth data = U) :
    (atom i).native U data = FractionExpr.atom (dataRegister data i) := by
  have hWidth : slot data 0 = U := hU
  simp [FractionTemplate.native, atom, Template.native, dataRegister,
    base, stride, UniformFractionTemplate.U, Number.literal, Number.slot, Number.add, Number.mul, hWidth]
  congr 1 <;> first | rfl | funext j; congr 1 <;> omega

@[simp] theorem native_zero (data : Word) :
    zero.native U data = FractionExpr.literal RationalWordFraction.zero := rfl

@[simp] theorem native_one (data : Word) :
    one.native U data = FractionExpr.literal RationalWordFraction.one := rfl

@[simp] theorem native_negate (a : FractionTemplate) (data : Word) :
    (negate a).native U data = (a.native U data).negate := rfl
@[simp] theorem native_select (c : Template .bit) (a b : FractionTemplate) (data : Word) :
    (select c a b).native U data = FractionExpr.select (c.native U data) (a.native U data) (b.native U data) := rfl
@[simp] theorem native_ofBool (c : Template .bit) (data : Word) :
    (ofBool c).native U data = FractionExpr.ofBool (c.native U data) := rfl
@[simp] theorem native_truth (a : FractionTemplate) (data : Word) :
    (truth a).native U data = (a.native U data).truth := rfl
@[simp] theorem native_add (a b : FractionTemplate) (data : Word) :
    (add a b).native U data = (a.native U data).add (b.native U data) := rfl
@[simp] theorem native_sub (a b : FractionTemplate) (data : Word) :
    (sub a b).native U data = (a.native U data).sub (b.native U data) := rfl
@[simp] theorem native_mul (a b : FractionTemplate) (data : Word) :
    (mul a b).native U data = (a.native U data).mul (b.native U data) := rfl
@[simp] theorem native_div (a b : FractionTemplate) (data : Word) :
    (div a b).native U data = (a.native U data).div (b.native U data) := rfl
@[simp] theorem native_leq (a b : FractionTemplate) (data : Word) :
    (leq a b).native U data = (a.native U data).leq (b.native U data) := rfl
@[simp] theorem native_less (a b : FractionTemplate) (data : Word) :
    (less a b).native U data = (a.native U data).less (b.native U data) := rfl
@[simp] theorem native_equal (a b : FractionTemplate) (data : Word) :
    (equal a b).native U data = (a.native U data).equal (b.native U data) := rfl
@[simp] theorem native_maximum (a b : FractionTemplate) (data : Word) :
    (maximum a b).native U data = (a.native U data).maximum (b.native U data) := rfl
@[simp] theorem native_minimum (a b : FractionTemplate) (data : Word) :
    (minimum a b).native U data = (a.native U data).minimum (b.native U data) := rfl

/-- A literal Boolean and its raw constant address have identical native
compilation behavior, including the entire cache. -/
theorem compile_constant_address (b : Bool) (aig : AIG (Fin K)) :
    (Expr.bit (w := U) (.ofRaw b.toNat)).compile aig = (Expr.literal (w := U) (s := .bit) b).compile aig := by
  cases b <;> simp [Expr.compile, constant, writeRef, AIG.mkConstCached, Pure.pure, StateT.pure, AIG.Fanin.mk] <;> rfl

theorem literal_compile (data : Word) (hSign : slot data 1 ≤ 1) (aig : AIG (Fin K)) :
    (literal.native U data).compile aig = (FractionExpr.literal (dataLiteral U data)).compile aig := by
  have hSignValue : slot data 1 = (decide (slot data 1 = 1)).toNat := by
    by_cases h : slot data 1 = 0
    · simp [h]
    · have h' : slot data 1 = 1 := by omega
      simp [h']
  change ((do
    let s ← (Expr.bit (w := U) (.ofRaw (slot data 1))).compile
    let n ← (Expr.literal (w := U) (s := .word) (BitVec.ofNat U (slot data 2))).compile
    let d ← (Expr.literal (w := U) (s := .word) (BitVec.ofNat U (slot data 3))).compile
    pure (⟨s, n, d⟩ : FractionRegister U)) aig) = _
  have hCompile :
      (Expr.bit (w := U) (.ofRaw (slot data 1))).compile (α := Fin K) =
        (Expr.literal (w := U) (s := .bit) (decide (slot data 1 = 1))).compile := by
    funext t
    conv_lhs => rw [hSignValue]
    exact compile_constant_address _ t
  rw [hCompile]
  rfl

/-- The native instruction selected by the fourteen concrete source tags. -/
def nativeInstruction (tag : ℕ) (data : Word) : FractionExpr U :=
  let a := FractionExpr.atom (dataRegister data 0)
  let b := FractionExpr.atom (dataRegister data 1)
  let c := FractionExpr.atom (dataRegister data 2)
  match tag with
  | 0 => .literal (dataLiteral U data)
  | 1 => a
  | 2 => a.add b
  | 3 => a.sub b
  | 4 => a.mul b
  | 5 => a.div b
  | 6 => a.negate
  | 7 => a.maximum b
  | 8 => a.minimum b
  | 9 => .ofBool (a.leq b)
  | 10 => .ofBool (a.less b)
  | 11 => .ofBool (a.equal b)
  | 12 => .select c.truth a b
  | 13 => .ofBool (.bit (dataCall data))
  | _ => .literal RationalWordFraction.zero

theorem instruction_native_compile (tag : ℕ) (data : Word) (hU : wordWidth data = U)
    (hSign : tag = 0 → slot data 1 ≤ 1) (aig : AIG (Fin K)) :
    ((instruction tag).native U data).compile aig = (nativeInstruction tag data).compile aig := by
  by_cases h : tag < 14
  · interval_cases tag
    · exact literal_compile data (hSign rfl) aig
    all_goals
      simp only [instruction, nativeInstruction, native_atom _ _ hU, native_add,
        native_sub, native_mul, native_div, native_negate, native_maximum, native_minimum,
        native_ofBool, native_leq, native_less, native_equal, native_select, native_truth] <;> rfl
  · have hz : tag = tag - 14 + 14 := by omega
    rw [hz]
    rfl

end FairDivision.Optimization.UniformFractionTemplate
