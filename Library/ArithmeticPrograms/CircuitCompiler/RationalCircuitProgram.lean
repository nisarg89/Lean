import Algorithms.Complexity.BooleanCircuits.BooleanCircuitCore
import Lax109476Proofs.RationalSizeBounds
import Mathlib.Tactic

/-!
# Scoped raw-fraction programs for rational field circuits

Fractions retain their actual uncancelled numerator and denominator. Arithmetic
uses natural crossproducts, sign comparison and guarded reciprocal; it never
calls rational normalization. Comparisons and Boolean circuit replies are the
fractions zero or one. A selected fraction is copied literally. A program is
an address-ordered instruction array, and its raw binary-width recurrence
charges both operands of arithmetic while taking maxima for copied branches.
This is the common interface consumed by the verified arithmetic bit-blaster
compiler and by the explicit End-of-Line field program.

-/

set_option autoImplicit false

namespace FairDivision.Optimization.RationalCircuitProgram

open FairDivision.FE

/-- Raw signed rational data; zero may have either sign. -/
structure Fraction where
  negative : Bool
  numerator : ℕ
  denominator : ℕ
  denominator_pos : 0 < denominator
  deriving Repr

def Fraction.signedNumerator (a : Fraction) : ℤ :=
  if a.negative then -(a.numerator : ℤ) else (a.numerator : ℤ)

def Fraction.value (a : Fraction) : ℚ :=
  (a.signedNumerator : ℚ) / (a.denominator : ℚ)

def Fraction.zero : Fraction := ⟨false, 0, 1, by decide⟩

def Fraction.one : Fraction := ⟨false, 1, 1, by decide⟩

def Fraction.ofBool (b : Bool) : Fraction := if b then .one else .zero

/-- Only literal constants use their existing canonical rational fields. -/
def Fraction.ofRat (q : ℚ) : Fraction :=
  ⟨decide (q.num < 0), q.num.natAbs, q.den, q.den_pos⟩

def Fraction.negate (a : Fraction) : Fraction := { a with negative := !a.negative }

/-- Sign and magnitude of the sum of two already cross-multiplied fields. -/
def signedSum (negativeA negativeB : Bool) (a b : ℕ) : Bool × ℕ :=
  if negativeA = negativeB then (negativeA, a + b)
  else if a < b then (negativeB, b - a) else (negativeA, a - b)

def Fraction.add (a b : Fraction) : Fraction :=
  let s := signedSum a.negative b.negative
    (a.numerator * b.denominator) (b.numerator * a.denominator)
  ⟨s.1, s.2, a.denominator * b.denominator,
    Nat.mul_pos a.denominator_pos b.denominator_pos⟩

def Fraction.sub (a b : Fraction) : Fraction := a.add b.negate

def Fraction.mul (a b : Fraction) : Fraction :=
  ⟨Bool.xor a.negative b.negative, a.numerator * b.numerator,
    a.denominator * b.denominator, Nat.mul_pos a.denominator_pos b.denominator_pos⟩

/-- A zero divisor returns literal zero, including a negative spelling of zero. -/
def Fraction.div (a b : Fraction) : Fraction :=
  if h : b.numerator = 0 then .zero
  else ⟨Bool.xor a.negative b.negative, a.numerator * b.denominator,
    a.denominator * b.numerator, Nat.mul_pos a.denominator_pos (Nat.pos_of_ne_zero h)⟩

def Fraction.maximum (a b : Fraction) : Fraction := if a.value ≤ b.value then b else a

def Fraction.minimum (a b : Fraction) : Fraction := if a.value ≤ b.value then a else b

/-- The condition is a raw fraction, interpreted by nonzero magnitude. -/
def Fraction.select (condition left right : Fraction) : Fraction :=
  if condition.numerator = 0 then right else left

def Fraction.truth (a : Fraction) : Bool := decide (a.numerator ≠ 0)

def Fraction.width (a : Fraction) : ℕ := max a.numerator.size a.denominator.size

/-- Input grid coordinates are not normalized, so their common denominator
is retained literally and the raw input-width bound is immediate. -/
def gridCoordinate (M : ℕ) (hM : 2 ≤ M) (x : ℕ) : Fraction :=
  ⟨false, x, M - 1, by omega⟩

@[simp] theorem value_zero : Fraction.zero.value = 0 := by
  simp [Fraction.zero, Fraction.value, Fraction.signedNumerator]

@[simp] theorem value_one : Fraction.one.value = 1 := by
  simp [Fraction.one, Fraction.value, Fraction.signedNumerator]

@[simp] theorem value_ofBool (b : Bool) : (Fraction.ofBool b).value = if b then 1 else 0 := by
  cases b <;> simp [Fraction.ofBool]

@[simp] theorem value_gridCoordinate (M : ℕ) (hM : 2 ≤ M) (x : ℕ) :
    (gridCoordinate M hM x).value = (x : ℚ) / (M - 1 : ℕ) := by
  simp [gridCoordinate, Fraction.value, Fraction.signedNumerator]

theorem gridCoordinate_width (M : ℕ) (hM : 2 ≤ M) (x : ℕ) (hx : x < M) :
    (gridCoordinate M hM x).width ≤ M.size + 2 := by
  have hn := Nat.size_le_size (Nat.le_of_lt hx)
  have hd := Nat.size_le_size (Nat.sub_le M 1)
  simp only [gridCoordinate, Fraction.width]
  exact (max_le hn hd).trans (by omega)

/-- Instruction references are finite addresses; circuit arguments are raw
zero/nonzero cells fed to the supplied actual «scoped» Boolean circuit. -/
inductive Op (inputs cells : ℕ) where
  | literal (q : ℚ)
  | coordinate (j : Fin inputs)
  | add (left right : Fin cells)
  | sub (left right : Fin cells)
  | mul (left right : Fin cells)
  | div (left right : Fin cells)
  | negate (arg : Fin cells)
  | maximum (left right : Fin cells)
  | minimum (left right : Fin cells)
  | leq (left right : Fin cells)
  | less (left right : Fin cells)
  | equal (left right : Fin cells)
  | select (condition left right : Fin cells)
  | circuit (arity gates : ℕ) (C : BoolCircuit arity 1 gates)
      («scoped» : C.WellScoped) (args : Fin arity → Fin cells)

def Op.references {inputs cells : ℕ} : Op inputs cells → List (Fin cells)
  | .literal _ | .coordinate _ => []
  | .add a b | .sub a b | .mul a b | .div a b | .maximum a b | .minimum a b |
      .leq a b | .less a b | .equal a b => [a, b]
  | .negate a => [a]
  | .select c a b => [c, a, b]
  | .circuit _ _ _ _ args => List.ofFn args

def Op.WellScoped {inputs cells : ℕ} (i : Fin cells) (op : Op inputs cells) : Prop :=
  ∀ j ∈ op.references, j.val < i.val

def Op.eval {inputs cells : ℕ} (op : Op inputs cells)
    (input : Fin inputs → Fraction) (cell : Fin cells → Fraction) : Fraction :=
  match op with
  | .literal q => .ofRat q
  | .coordinate j => input j
  | .add a b => (cell a).add (cell b)
  | .sub a b => (cell a).sub (cell b)
  | .mul a b => (cell a).mul (cell b)
  | .div a b => (cell a).div (cell b)
  | .negate a => (cell a).negate
  | .maximum a b => (cell a).maximum (cell b)
  | .minimum a b => (cell a).minimum (cell b)
  | .leq a b => .ofBool (decide ((cell a).value ≤ (cell b).value))
  | .less a b => .ofBool (decide ((cell a).value < (cell b).value))
  | .equal a b => .ofBool (decide ((cell a).value = (cell b).value))
  | .select c a b => .select (cell c) (cell a) (cell b)
  | .circuit _ _ C _ args => .ofBool (C.eval (fun j => (cell (args j)).truth) 0)

/-- Width of the raw fields, not of a subsequently reduced rational value. -/
def Op.widthBudget {inputs cells : ℕ} (W0 : ℕ) (cell : Fin cells → ℕ) : Op inputs cells → ℕ
  | .literal q => max q.num.natAbs.size q.den.size + 2
  | .coordinate _ => W0
  | .add a b | .sub a b | .mul a b | .div a b => cell a + cell b + 3
  | .negate a => cell a
  | .maximum a b | .minimum a b => max (cell a) (cell b)
  | .select _ a b => max (cell a) (cell b)
  | .leq _ _ | .less _ _ | .equal _ _ | .circuit _ _ _ _ _ => 1

/-- One instruction still carries the gate count of any actual circuit call.
The arithmetic compiler later charges width-dependent arithmetic gate costs. -/
def Op.operationCost {inputs cells : ℕ} : Op inputs cells → ℕ
  | .circuit _ gates _ _ _ => gates + 1
  | _ => 1

structure Program (inputs outputs cells : ℕ) where
  code : Fin cells → Op inputs cells
  output : Fin outputs → Fin cells

def Program.WellScoped {inputs outputs cells : ℕ} (p : Program inputs outputs cells) : Prop :=
  ∀ i, (p.code i).WellScoped i

/-- Total address recursion uses zero only for an invalid forward reference.
The «scoped» program promise rules every such branch out of a certificate. -/
def Program.evalCell {inputs outputs cells : ℕ} (p : Program inputs outputs cells)
    (input : Fin inputs → Fraction) (i : Fin cells) : Fraction :=
  (p.code i).eval input (fun j =>
    if hj : j.val < i.val then p.evalCell input j else Fraction.zero)
termination_by i.val

def Program.eval {inputs outputs cells : ℕ} (p : Program inputs outputs cells)
    (input : Fin inputs → Fraction) : Fin outputs → Fraction :=
  fun j => p.evalCell input (p.output j)

def Program.widthAt {inputs outputs cells : ℕ} (p : Program inputs outputs cells)
    (W0 : ℕ) (i : Fin cells) : ℕ :=
  (p.code i).widthBudget W0 (fun j =>
    if hj : j.val < i.val then p.widthAt W0 j else 1)
termination_by i.val

def Program.rawWidth {inputs outputs cells : ℕ} (p : Program inputs outputs cells) (W0 : ℕ) : ℕ :=
  (List.ofFn (p.widthAt W0)).foldr max 1

def Program.operationCost {inputs outputs cells : ℕ} (p : Program inputs outputs cells) : ℕ :=
  ∑ i : Fin cells, (p.code i).operationCost

/-- Literal grid semantics used by the Boolean compiler's input layer. -/
def Program.evalGrid {inputs outputs cells : ℕ} (p : Program inputs outputs cells)
    (M : ℕ) (hM : 2 ≤ M) (x : Fin inputs → Fin M) : Fin outputs → Fraction :=
  p.eval (fun j => gridCoordinate M hM (x j).val)

theorem Op.eval_congr {inputs cells : ℕ} (op : Op inputs cells)
    (input : Fin inputs → Fraction) (a b : Fin cells → Fraction)
    (h : ∀ j ∈ op.references, a j = b j) : op.eval input a = op.eval input b := by
  cases op with
  | literal q => rfl
  | coordinate j => rfl
  | add j k =>
      simp only [Op.eval, h j (by simp [Op.references]),
        h k (by simp [Op.references])]
  | sub j k =>
      simp only [Op.eval, h j (by simp [Op.references]),
        h k (by simp [Op.references])]
  | mul j k =>
      simp only [Op.eval, h j (by simp [Op.references]),
        h k (by simp [Op.references])]
  | div j k =>
      simp only [Op.eval, h j (by simp [Op.references]),
        h k (by simp [Op.references])]
  | maximum j k =>
      simp only [Op.eval, h j (by simp [Op.references]),
        h k (by simp [Op.references])]
  | minimum j k =>
      simp only [Op.eval, h j (by simp [Op.references]),
        h k (by simp [Op.references])]
  | leq j k =>
      simp only [Op.eval, h j (by simp [Op.references]),
        h k (by simp [Op.references])]
  | less j k =>
      simp only [Op.eval, h j (by simp [Op.references]),
        h k (by simp [Op.references])]
  | equal j k =>
      simp only [Op.eval, h j (by simp [Op.references]),
        h k (by simp [Op.references])]
  | negate j => simp only [Op.eval, h j (by simp [Op.references])]
  | select c j k => simp only [Op.eval, h c (by simp [Op.references]),
      h j (by simp [Op.references]), h k (by simp [Op.references])]
  | circuit arity gates C «scoped» args =>
      have hArgs : (fun j => (a (args j)).truth) = fun j => (b (args j)).truth := by
        funext j
        rw [h (args j) (by simp [Op.references])]
      simp only [Op.eval, hArgs]

/-- A «scoped» instruction reads exactly its earlier raw-cell values. -/
theorem Program.evalCell_eq {inputs outputs cells : ℕ} (p : Program inputs outputs cells)
    (hp : p.WellScoped) (input : Fin inputs → Fraction) (i : Fin cells) :
    p.evalCell input i = (p.code i).eval input (p.evalCell input) := by
  rw [Program.evalCell]
  apply Op.eval_congr
  intro j hj
  simp only [dif_pos (hp i j hj)]

end FairDivision.Optimization.RationalCircuitProgram
