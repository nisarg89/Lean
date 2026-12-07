import ArithmeticPrograms.CircuitCompiler.RationalCircuitExpressions
import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineOrthogonalProjection
import Algorithms.Complexity.EndOfLine.FieldGeometry.HardnessEndOfLineTubeProxy
import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineThreeShellField
import Mathlib.Tactic

/-!
# Literal rational-program primitives for the actual End-of-Line field

Every definition below is finite expression syntax lowering to the shared
address-ordered raw-fraction program. The only graph operations are calls to
the supplied actual scoped predecessor/successor Boolean circuits. Vector
sums and tests are finite unrolled coordinate folds. Projection, shell,
corner, cap and entrance formulas retain the literal definitions used by the
mathematical field, including its guarded zero-division convention.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram

open FairDivision.Optimization.RationalCircuitProgram
open ThreeShellField
open scoped BigOperators

abbrev Expr (inputs : ℕ) := Expression inputs
abbrev Vec (inputs D : ℕ) := Fin D → Expr inputs
abbrev Node (inputs N : ℕ) := Fin N → Expr inputs

variable {inputs D N : ℕ}

def value (input : Fin inputs → Fraction) (e : Expr inputs) : ℚ := (e.eval input).value

def truth (input : Fin inputs → Fraction) (e : Expr inputs) : Bool := (e.eval input).truth

def vectorValue (input : Fin inputs → Fraction) (v : Vec inputs D) : Fin D → ℚ :=
  fun i => value input (v i)

def nodeValue (input : Fin inputs → Fraction) (v : Node inputs N) : Fin N → Bool :=
  fun i => truth input (v i)

@[simp] theorem value_literal (input : Fin inputs → Fraction) (q : ℚ) :
    value input (.literal q) = q := by simp [value, Expression.eval]

@[simp] theorem value_coordinate (input : Fin inputs → Fraction) (j : Fin inputs) :
    value input (.coordinate j) = (input j).value := rfl

@[simp] theorem value_add (input : Fin inputs → Fraction) (a b : Expr inputs) :
    value input (.add a b) = value input a + value input b := by simp [value, Expression.eval]

@[simp] theorem value_sub (input : Fin inputs → Fraction) (a b : Expr inputs) :
    value input (.sub a b) = value input a - value input b := by simp [value, Expression.eval]

@[simp] theorem value_mul (input : Fin inputs → Fraction) (a b : Expr inputs) :
    value input (.mul a b) = value input a * value input b := by simp [value, Expression.eval]

@[simp] theorem value_div (input : Fin inputs → Fraction) (a b : Expr inputs) :
    value input (.div a b) = value input a / value input b := by simp [value, Expression.eval]

@[simp] theorem value_negate (input : Fin inputs → Fraction) (a : Expr inputs) :
    value input (.negate a) = -value input a := by simp [value, Expression.eval]

@[simp] theorem value_maximum (input : Fin inputs → Fraction) (a b : Expr inputs) :
    value input (.maximum a b) = max (value input a) (value input b) := by simp [value, Expression.eval]

@[simp] theorem value_minimum (input : Fin inputs → Fraction) (a b : Expr inputs) :
    value input (.minimum a b) = min (value input a) (value input b) := by simp [value, Expression.eval]

@[simp] theorem truth_iff (input : Fin inputs → Fraction) (e : Expr inputs) :
    truth input e = true ↔ value input e ≠ 0 := by simp [truth, value]

@[simp] theorem value_select (input : Fin inputs → Fraction) (c a b : Expr inputs) :
    value input (.select c a b) = if truth input c then value input a else value input b := by
  simp only [value, Expression.eval, Fraction.value_select, truth, Fraction.truth_eq_true]

private theorem truth_fraction_ofBool (b : Bool) : (Fraction.ofBool b).truth = b := by
  cases b <;> decide

@[simp] theorem truth_less (input : Fin inputs → Fraction) (a b : Expr inputs) :
    truth input (.less a b) = decide (value input a < value input b) := by
  exact truth_fraction_ofBool _

@[simp] theorem truth_leq (input : Fin inputs → Fraction) (a b : Expr inputs) :
    truth input (.leq a b) = decide (value input a ≤ value input b) := by
  exact truth_fraction_ofBool _

@[simp] theorem truth_equal (input : Fin inputs → Fraction) (a b : Expr inputs) :
    truth input (.equal a b) = decide (value input a = value input b) := by
  exact truth_fraction_ofBool _

def ofBool (b : Bool) : Expr inputs := .literal (if b then 1 else 0)

def boolNot (e : Expr inputs) : Expr inputs := .equal e (.literal 0)

def boolAnd (a b : Expr inputs) : Expr inputs := .select a b (.literal 0)

def boolOr (a b : Expr inputs) : Expr inputs := .select a (.literal 1) b

def allList (xs : List (Expr inputs)) : Expr inputs :=
  xs.foldr boolAnd (.literal 1)

def all (f : Fin D → Expr inputs) : Expr inputs := allList (List.ofFn f)

def boolFlag (e : Expr inputs) : Expr inputs := .select e (.literal 1) (.literal 0)

def equalNode (u v : Node inputs N) : Expr inputs :=
  all (fun i => .equal (boolFlag (u i)) (boolFlag (v i)))

def equalVector (u v : Vec inputs D) : Expr inputs := all (fun i => .equal (u i) (v i))

def literalNode (u : Fin N → Bool) : Node inputs N := fun i => ofBool (u i)

@[simp] theorem truth_ofBool (input : Fin inputs → Fraction) (b : Bool) : truth input (ofBool b) = b := by
  cases b <;> simp [truth, ofBool, Expression.eval, Fraction.ofRat, Fraction.truth]

@[simp] theorem truth_boolNot (input : Fin inputs → Fraction) (e : Expr inputs) :
    truth input (boolNot e) = !truth input e := by
  cases h : truth input e
  · have hz : value input e = 0 := by
      by_contra hn
      have ht := (truth_iff input e).2 hn
      simp [h] at ht
    simp only [boolNot, truth_equal, value_literal, hz, decide_true, Bool.not_false]
  · have hn := (truth_iff input e).1 h
    simp only [boolNot, truth_equal, value_literal, hn, decide_false, Bool.not_true]

@[simp] theorem truth_boolAnd (input : Fin inputs → Fraction) (a b : Expr inputs) :
    truth input (boolAnd a b) = (truth input a && truth input b) := by
  apply Bool.eq_iff_iff.mpr
  cases h : truth input a <;> simp only [Bool.false_and, Bool.true_and, Bool.false_or, Bool.true_or,
    truth_iff, boolAnd, value_select, h, Bool.false_eq_true, eq_self, if_false, if_true, value_literal] <;> norm_num

@[simp] theorem truth_boolOr (input : Fin inputs → Fraction) (a b : Expr inputs) :
    truth input (boolOr a b) = (truth input a || truth input b) := by
  apply Bool.eq_iff_iff.mpr
  cases h : truth input a <;> simp only [Bool.false_and, Bool.true_and, Bool.false_or, Bool.true_or,
    truth_iff, boolOr, value_select, h, Bool.false_eq_true, eq_self, if_false, if_true, value_literal] <;> norm_num

@[simp] theorem truth_allList (input : Fin inputs → Fraction) (xs : List (Expr inputs)) :
    truth input (allList xs) = true ↔ ∀ e ∈ xs, truth input e = true := by
  induction xs with
  | nil => simp [allList, truth_iff]
  | cons e xs ih =>
    change truth input (boolAnd e (allList xs)) = true ↔ _
    rw [truth_boolAnd, Bool.and_eq_true, ih]
    simp only [List.mem_cons, forall_eq_or_imp]

@[simp] theorem truth_all (input : Fin inputs → Fraction) (f : Fin D → Expr inputs) :
    truth input (all f) = true ↔ ∀ i, truth input (f i) = true := by
  rw [all, truth_allList]
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
@[simp] theorem nodeValue_literalNode (input : Fin inputs → Fraction) (u : Fin N → Bool) :
    nodeValue input (literalNode u) = u := by funext i; simp [nodeValue, literalNode]

@[simp] theorem truth_equalNode (input : Fin inputs → Fraction) (u v : Node inputs N) :
    truth input (equalNode u v) = decide (nodeValue input u = nodeValue input v) := by
  apply Bool.eq_iff_iff.mpr
  simp only [equalNode, truth_all, truth_equal, decide_eq_true_eq]
  constructor
  · intro h
    funext i
    have hv := h i
    simp only [boolFlag, value_select, value_literal] at hv
    cases h₁ : truth input (u i) <;> cases h₂ : truth input (v i) <;>
      simp only [nodeValue, h₁, h₂, Bool.false_eq_true, eq_self, if_false, if_true] at hv ⊢ <;> norm_num at hv
  · intro h i
    have hi := congrFun h i
    simp only [boolFlag, value_select, value_literal, nodeValue] at *
    rw [hi]

/-- Restrict the actual supplied Boolean circuit to a designated output gate. -/
def outputCircuit {gates : ℕ} (C : FairDivision.FE.BoolCircuit N N gates) (j : Fin N) :
    FairDivision.FE.BoolCircuit N 1 gates := ⟨C.gate, fun _ => C.output j⟩

def circuitNode {gates : ℕ} (C : FairDivision.FE.BoolCircuit N N gates)
    (hC : C.WellScoped) (u : Node inputs N) : Node inputs N :=
  fun j => .circuit N gates (outputCircuit C j) hC u

@[simp] theorem nodeValue_circuitNode {gates : ℕ} (input : Fin inputs → Fraction)
    (C : FairDivision.FE.BoolCircuit N N gates) (hC : C.WellScoped) (u : Node inputs N) :
    nodeValue input (circuitNode C hC u) = C.eval (nodeValue input u) := by
  funext j
  change (Fraction.ofBool _).truth = _
  rw [truth_fraction_ofBool]
  let x := nodeValue input u
  have same (k : Fin gates) : (outputCircuit C j).evalGate x k = C.evalGate x k := by
    induction k using (measure (fun k : Fin gates => k.val)).wf.induction with
    | h k ih =>
      rw [FairDivision.FE.BoolCircuit.evalGate, FairDivision.FE.BoolCircuit.evalGate]
      simp only [outputCircuit]
      have agree (a : Fin gates) (ha : a.val < k.val) :
          (⟨C.gate, fun _ : Fin 1 => C.output j⟩ : FairDivision.FE.BoolCircuit N 1 gates).evalGate x a = C.evalGate x a := ih a ha
      have hscoped := hC k
      cases e : C.gate k with
      | input a => rfl
      | constant b => rfl
      | negate a =>
        have ha : a.val < k.val := by simpa only [e, FairDivision.FE.BoolGate.WellScoped] using hscoped
        simp only [ha, dite_true, agree a ha]
      | conj a b | disj a b | exclusiveOr a b =>
        have hs : a.val < k.val ∧ b.val < k.val := by simpa only [e, FairDivision.FE.BoolGate.WellScoped] using hscoped
        simp only [hs.1, hs.2, dite_true, agree a hs.1, agree b hs.2]
  exact same (C.output j)

def sum (f : Fin D → Expr inputs) : Expr inputs :=
  (List.ofFn f).foldr Expression.add (.literal 0)

@[simp] theorem value_sum (input : Fin inputs → Fraction) (f : Fin D → Expr inputs) :
    value input (sum f) = ∑ i, value input (f i) := by
  have hList : ∀ xs : List (Expr inputs),
      value input (xs.foldr Expression.add (.literal 0)) = (xs.map (value input)).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih]
  simpa [sum, List.map_ofFn, List.sum_ofFn] using hList (List.ofFn f)

def abs (e : Expr inputs) : Expr inputs := .maximum e (.negate e)

def clip (e : Expr inputs) : Expr inputs := .maximum (.literal 0) (.minimum e (.literal 1))

def difference (a b : Vec inputs D) : Vec inputs D := fun i => .sub (b i) (a i)

def dot (a b : Vec inputs D) : Expr inputs := sum (fun i => .mul (a i) (b i))

def squareNorm (a : Vec inputs D) : Expr inputs := dot a a

def scaled (a : Expr inputs) (v : Vec inputs D) : Vec inputs D := fun i => .mul a (v i)

def blend (a : Expr inputs) (v : Vec inputs D) (b : Expr inputs) (w : Vec inputs D) : Vec inputs D :=
  fun i => .add (.mul a (v i)) (.mul b (w i))

def selectVector (c : Expr inputs) (a b : Vec inputs D) : Vec inputs D :=
  fun i => .select c (a i) (b i)

def lineParameter (start finish x : Vec inputs D) : Expr inputs :=
  .div (dot (difference start finish) (difference start x)) (squareNorm (difference start finish))

def projectionNormal (start finish x : Vec inputs D) : Vec inputs D :=
  difference x (fun i => .add (start i) (.mul (lineParameter start finish x) (.sub (finish i) (start i))))

def radiusParameter (normal : Vec inputs D) (h : Expr inputs) : Expr inputs :=
  .div (squareNorm normal) (.mul h h)

/-- Literal original shell branches and their original weak comparisons. -/
def profile (tangent normal default : Vec inputs D) (h : Expr inputs) : Vec inputs D :=
  let q := radiusParameter normal h
  let radial := scaled (.div (.literal 1) h) normal
  selectVector (.leq q (.literal 1))
    (blend (.sub (.literal 1) q) tangent q radial)
    (selectVector (.leq q (.literal 4))
      (blend (.div (.sub (.literal 4) q) (.literal 3)) radial
        (.div (.sub q (.literal 1)) (.literal 3)) (scaled (.literal (-1)) tangent))
      (selectVector (.leq q (.literal 9))
        (blend (.div (.sub (.literal 9) q) (.literal 5)) (scaled (.literal (-1)) tangent)
          (.div (.sub q (.literal 4)) (.literal 5)) default) default))

@[simp] theorem value_abs (input : Fin inputs → Fraction) (e : Expr inputs) :
    value input (abs e) = |value input e| := by simp only [abs, value_maximum, value_negate]; rfl

@[simp] theorem value_clip (input : Fin inputs → Fraction) (e : Expr inputs) :
    value input (clip e) = TubeProxy.clip (value input e) := by simp [clip, TubeProxy.clip]

@[simp] theorem value_dot (input : Fin inputs → Fraction) (a b : Vec inputs D) :
    value input (dot a b) = ThreeShellField.dot (vectorValue input a) (vectorValue input b) := by
  simp [dot, ThreeShellField.dot, vectorValue]

@[simp] theorem value_squareNorm (input : Fin inputs → Fraction) (a : Vec inputs D) :
    value input (squareNorm a) = ThreeShellField.squareNorm (vectorValue input a) := by
  simp [squareNorm, ThreeShellField.dot, ThreeShellField.squareNorm, pow_two]

@[simp] theorem vectorValue_difference (input : Fin inputs → Fraction) (a b : Vec inputs D) :
    vectorValue input (difference a b) = OrthogonalProjection.difference
      (vectorValue input a) (vectorValue input b) := by funext i; simp [difference, vectorValue, OrthogonalProjection.difference]

@[simp] theorem value_lineParameter (input : Fin inputs → Fraction) (a b x : Vec inputs D) :
    value input (lineParameter a b x) = OrthogonalProjection.lineParameter
      (vectorValue input a) (vectorValue input b) (vectorValue input x) := by
  simp [lineParameter, OrthogonalProjection.lineParameter]

@[simp] theorem vectorValue_projectionNormal (input : Fin inputs → Fraction) (a b x : Vec inputs D) :
    vectorValue input (projectionNormal a b x) = OrthogonalProjection.normal
      (vectorValue input a) (vectorValue input b) (vectorValue input x) := by
  funext i
  simp [projectionNormal, difference, vectorValue, OrthogonalProjection.normal, OrthogonalProjection.projection,
    OrthogonalProjection.point, OrthogonalProjection.difference]

@[simp] theorem value_radiusParameter (input : Fin inputs → Fraction) (normal : Vec inputs D) (h : Expr inputs) :
    value input (radiusParameter normal h) = ThreeShellField.radiusParameter (vectorValue input normal) (value input h) := by
  simp [radiusParameter, ThreeShellField.radiusParameter, pow_two]

@[simp] theorem vectorValue_scaled (input : Fin inputs → Fraction) (a : Expr inputs) (v : Vec inputs D) :
    vectorValue input (scaled a v) = ThreeShellField.scaled (value input a) (vectorValue input v) := by
  funext i
  simp [scaled, ThreeShellField.scaled, vectorValue]

@[simp] theorem vectorValue_blend (input : Fin inputs → Fraction) (a b : Expr inputs) (v w : Vec inputs D) :
    vectorValue input (blend a v b w) = ThreeShellField.blend
      (value input a) (vectorValue input v) (value input b) (vectorValue input w) := by
  funext i
  simp [blend, ThreeShellField.blend, vectorValue]

@[simp] theorem vectorValue_selectVector (input : Fin inputs → Fraction) (c : Expr inputs) (a b : Vec inputs D) :
    vectorValue input (selectVector c a b) =
      if truth input c then vectorValue input a else vectorValue input b := by
  funext i
  by_cases h : truth input c = true <;> simp [selectVector, vectorValue, h]

@[simp] theorem vectorValue_profile (input : Fin inputs → Fraction)
    (tangent normal default : Vec inputs D) (h : Expr inputs) :
    vectorValue input (profile tangent normal default h) = ThreeShellField.profile
      (vectorValue input tangent) (vectorValue input normal) (vectorValue input default) (value input h) := by
  simp [profile, ThreeShellField.profile, ThreeShellField.normalDirection, vectorValue_scaled]

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram
