import ArithmeticPrograms.Rational.RationalPostorderExpressions

/-! Symbolic denotation and finite-sum constructors for the exact numerical
postorder evaluator. All input variables remain explicit natural indices. -/

set_option autoImplicit false

namespace FairDivision.Optimization.RationalPostorderExpressions

def Expr.denote (x : ℕ → ℚ) : Expr → ℚ
  | .literal q => q
  | .variable j => x j
  | .neg a => -a.denote x
  | .add a b => a.denote x+b.denote x
  | .sub a b => a.denote x-b.denote x
  | .mul a b => a.denote x*b.denote x

@[simp] theorem Expr.eval_eq_denote (e : Expr) (basis : ℕ) :
    e.eval basis=e.denote (variableValue basis) := by
  induction e <;> simp_all [Expr.eval,Expr.denote]

def sumList : List Expr → Expr
  | [] => .literal 0
  | a::as => .add a (sumList as)

def sumFin {k : ℕ} (f : Fin k → Expr) : Expr := sumList (List.ofFn f)

@[simp] theorem sumList_denote (x : ℕ → ℚ) (es : List Expr) :
    (sumList es).denote x=(es.map (fun e=>e.denote x)).sum := by
  induction es <;> simp_all [sumList,Expr.denote]

@[simp] theorem sumFin_denote {k : ℕ} (x : ℕ → ℚ) (f : Fin k → Expr) :
    (sumFin f).denote x=∑ i,(f i).denote x := by
  simp [sumFin,List.map_ofFn,List.sum_ofFn]

theorem sumList_size (es : List Expr) : (sumList es).size=1+(es.map (fun e=>e.size+1)).sum := by
  induction es <;> simp_all [sumList,Expr.size] <;> omega

theorem sumFin_size {k : ℕ} (f : Fin k → Expr) :
    (sumFin f).size = 1 + ∑ i, ((f i).size + 1) := by
  simp [sumFin,sumList_size,List.map_ofFn,List.sum_ofFn]

end FairDivision.Optimization.RationalPostorderExpressions
