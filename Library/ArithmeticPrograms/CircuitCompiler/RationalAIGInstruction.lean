import ArithmeticPrograms.CircuitCompiler.RationalAIGBooleanCallCorrectness

/-!
# Literal instruction lowering for scoped rational programs

The only externally supplied bit in the expression layer is the result of
an actual scoped Boolean call. The executable instruction constructor below
performs that call itself. All other instructions are bounded macros over
shared address registers.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.RationalAIGInstruction

open Std.Sat AIGRawBuilder AIGExpression RationalCircuitProgram RationalWordFraction
open RationalAIGMacros FairDivision.FE

variable {α : Type} [Hashable α] [DecidableEq α] {w inputs cells : ℕ}

def expression (op : Op inputs cells) (input : Fin inputs → FractionRegister w)
    (cell : Fin cells → FractionRegister w) (call : Wire) : FractionExpr w :=
  match op with
  | .literal q => .literal (encode (.ofRat q))
  | .coordinate j => .atom (input j)
  | .add a b => (FractionExpr.atom (cell a)).add (.atom (cell b))
  | .sub a b => (FractionExpr.atom (cell a)).sub (.atom (cell b))
  | .mul a b => (FractionExpr.atom (cell a)).mul (.atom (cell b))
  | .div a b => (FractionExpr.atom (cell a)).div (.atom (cell b))
  | .negate a => (FractionExpr.atom (cell a)).negate
  | .maximum a b => (FractionExpr.atom (cell a)).maximum (.atom (cell b))
  | .minimum a b => (FractionExpr.atom (cell a)).minimum (.atom (cell b))
  | .leq a b => .ofBool ((FractionExpr.atom (cell a)).leq (.atom (cell b)))
  | .less a b => .ofBool ((FractionExpr.atom (cell a)).less (.atom (cell b)))
  | .equal a b => .ofBool ((FractionExpr.atom (cell a)).equal (.atom (cell b)))
  | .select c a b => .select (FractionExpr.truth (.atom (cell c))) (.atom (cell a)) (.atom (cell b))
  | .circuit _ _ _ _ _ => .ofBool (.bit call)

/-- A circuit reply is physically constructed only on the circuit branch. -/
def callStage (op : Op inputs cells) (cell : Fin cells → FractionRegister w) :
    Builder α Wire :=
  match op with
  | .circuit _ _ C _ args => do
      let result ← RationalAIGBooleanCall.compile C (fun j => cell (args j))
      pure (result 0)
  | _ => pure RationalAIGBooleanCall.falseWire

def compile (op : Op inputs cells) (input : Fin inputs → FractionRegister w)
    (cell : Fin cells → FractionRegister w) : Builder α (FractionRegister w) := do
  let call ← callStage op cell
  (expression op input cell call).compile

theorem expression_size (op : Op inputs cells) (input : Fin inputs → FractionRegister w)
    (cell : Fin cells → FractionRegister w) (call : Wire) :
    (expression op input cell call).size ≤ 1000 := by
  cases op <;>
    simp [expression, FractionExpr.size, FractionExpr.atom, FractionExpr.literal,
      FractionExpr.add, FractionExpr.sub, FractionExpr.negate, FractionExpr.mul,
      FractionExpr.div, FractionExpr.select, FractionExpr.leq, FractionExpr.less,
      FractionExpr.equal, FractionExpr.maximum, FractionExpr.minimum, FractionExpr.truth,
      FractionExpr.ofBool, Expr.size]

theorem expression_valid (op : Op inputs cells) (input : Fin inputs → FractionRegister w)
    (cell : Fin cells → FractionRegister w) (call : Wire) (aig : AIG α)
    (hi : ∀ j, ValidFraction aig (input j)) (hc : ∀ j, ValidFraction aig (cell j))
    (hcall : validWire aig call) : (expression op input cell call).Valid aig := by
  cases op with
  | literal q => exact literal_valid _ aig
  | coordinate j => exact atom_valid aig _ (hi j)
  | add a b => exact add_valid _ _ aig (atom_valid aig _ (hc a)) (atom_valid aig _ (hc b))
  | sub a b => exact sub_valid _ _ aig (atom_valid aig _ (hc a)) (atom_valid aig _ (hc b))
  | mul a b => exact mul_valid _ _ aig (atom_valid aig _ (hc a)) (atom_valid aig _ (hc b))
  | div a b => exact div_valid _ _ aig (atom_valid aig _ (hc a)) (atom_valid aig _ (hc b))
  | negate a => exact negate_valid _ aig (atom_valid aig _ (hc a))
  | maximum a b => exact maximum_valid _ _ aig (atom_valid aig _ (hc a)) (atom_valid aig _ (hc b))
  | minimum a b => exact minimum_valid _ _ aig (atom_valid aig _ (hc a)) (atom_valid aig _ (hc b))
  | leq a b =>
      exact ofBool_valid _ aig (leq_valid _ _ aig (atom_valid aig _ (hc a)) (atom_valid aig _ (hc b)))
  | less a b =>
      exact ofBool_valid _ aig (less_valid _ _ aig (atom_valid aig _ (hc a)) (atom_valid aig _ (hc b)))
  | equal a b =>
      exact ofBool_valid _ aig (equal_valid _ _ aig (atom_valid aig _ (hc a)) (atom_valid aig _ (hc b)))
  | select c a b =>
      exact select_valid _ _ _ aig (truth_valid _ aig (atom_valid aig _ (hc c)))
        (atom_valid aig _ (hc a)) (atom_valid aig _ (hc b))
  | circuit _ _ _ _ _ => exact ofBool_valid _ aig ⟨hcall, rfl⟩

/-- The expression layer's sole call-specific semantic premise. It is
instantiated by RationalAIGBooleanCall.compile_correct in the next layer. -/
def CallValue (op : Op inputs cells) (values : Fin cells → Fraction) : Bool :=
  match op with
  | .circuit _ _ C _ args => C.eval (fun j => (values (args j)).truth) 0
  | _ => false

theorem expression_correct (op : Op inputs cells)
    (input : Fin inputs → FractionRegister w) (cell : Fin cells → FractionRegister w)
    (call : Wire) (bits : Wire → Bool) (words : Word w → BitVec w)
    (iv : Fin inputs → Fraction) (cv : Fin cells → Fraction)
    (hi : ∀ j, (FractionExpr.atom (input j)).eval bits words = encode (iv j))
    (hc : ∀ j, (FractionExpr.atom (cell j)).eval bits words = encode (cv j))
    (hw : ∀ j, (cv j).numerator < 2 ^ w)
    (hcross : ∀ a b, (cv a).numerator * (cv b).denominator < 2 ^ w)
    (hcall : bits call = CallValue op cv) :
    (expression op input cell call).eval bits words = encode (op.eval iv cv) := by
  cases op with
  | literal q => rfl
  | coordinate j => exact hi j
  | add a b =>
      simpa only [expression, eval_add, hc, Op.eval] using add_encode (cv a) (cv b) (hcross a b) (hcross b a)
  | sub a b =>
      simpa only [expression, eval_sub, hc, Op.eval] using sub_encode (cv a) (cv b) (hcross a b) (hcross b a)
  | mul a b => simpa only [expression, eval_mul, hc, Op.eval] using mul_encode (w := w) (cv a) (cv b)
  | div a b => simpa only [expression, eval_div, hc, Op.eval] using div_encode (cv a) (cv b) (hw b)
  | negate a => simpa only [expression, eval_negate, hc, Op.eval] using negate_encode (w := w) (cv a)
  | maximum a b => simpa only [expression, eval_maximum, hc, Op.eval] using maximum_encode (cv a) (cv b) (hcross a b) (hcross b a)
  | minimum a b => simpa only [expression, eval_minimum, hc, Op.eval] using minimum_encode (cv a) (cv b) (hcross a b) (hcross b a)
  | leq a b =>
      simp only [expression, eval_ofBool, eval_leq, hc, leq_encode _ _ (hcross a b) (hcross b a), Op.eval, encode_ofBool]
  | less a b =>
      simp only [expression, eval_ofBool, eval_less, hc, less_encode _ _ (hcross a b) (hcross b a), Op.eval, encode_ofBool]
  | equal a b =>
      simp only [expression, eval_ofBool, eval_equal, hc, equal_encode _ _ (hcross a b) (hcross b a), Op.eval, encode_ofBool]
  | select c a b =>
      simp only [expression, eval_select, eval_truth, hc, truth_encode _ (hw c),
        Op.eval, Fraction.truth, Fraction.select, RationalWordFraction.select]
      by_cases hz : (cv c).numerator = 0 <;> simp [hz]
  | circuit arity gates C hScoped args =>
      simp only [expression, eval_ofBool, Expr.eval, hcall, CallValue, Op.eval, encode_ofBool]

end FairDivision.Optimization.RationalAIGInstruction
