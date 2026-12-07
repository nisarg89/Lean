import ArithmeticPrograms.CircuitCompiler.RationalCircuitExpressions
import Mathlib.Tactic

/-!
# Raw-fraction resource accounting from actual expression trees

An arithmetic tree's unreduced fields have bit width at most its actual node
count times the largest literal/input width plus a fixed margin. This relies
on the raw crossproduct recurrence, rather than reducing the final rational.
Every actual embedded Boolean circuit is charged by its own gate count.
Finite sums below are additive tree-size bounds, so unrolling coordinate
sums does not introduce an exponential bit-width estimate.

-/

set_option autoImplicit false

namespace FairDivision.Optimization.RationalCircuitProgram.Expression

open scoped BigOperators

variable {inputs : ℕ}

def LiteralsBounded (B : ℕ) : Expression inputs → Prop
  | .literal q => max q.num.natAbs.size q.den.size + 2 ≤ B
  | .coordinate _ => True
  | .add a b | .sub a b | .mul a b | .div a b | .maximum a b | .minimum a b |
      .leq a b | .less a b | .equal a b => a.LiteralsBounded B ∧ b.LiteralsBounded B
  | .negate a => a.LiteralsBounded B
  | .select c a b => c.LiteralsBounded B ∧ a.LiteralsBounded B ∧ b.LiteralsBounded B
  | .circuit arity _ _ _ args => ∀ j : Fin arity, (args j).LiteralsBounded B

def CircuitsBounded (G : ℕ) : Expression inputs → Prop
  | .literal _ | .coordinate _ => True
  | .add a b | .sub a b | .mul a b | .div a b | .maximum a b | .minimum a b |
      .leq a b | .less a b | .equal a b => a.CircuitsBounded G ∧ b.CircuitsBounded G
  | .negate a => a.CircuitsBounded G
  | .select c a b => c.CircuitsBounded G ∧ a.CircuitsBounded G ∧ b.CircuitsBounded G
  | .circuit arity gates _ _ args => gates ≤ G ∧ ∀ j : Fin arity, (args j).CircuitsBounded G

theorem nodeCount_positive (e : Expression inputs) : 1 ≤ e.nodeCount := by
  cases e <;> simp only [nodeCount] <;> omega

private theorem foldr_max_le_sum_add_one (xs : List ℕ) : xs.foldr max 1 ≤ xs.sum + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.foldr_cons, List.sum_cons]; omega

/-- Actual raw intermediate width, charged to the finite expression tree. -/
theorem rawWidthBudget_le_nodes (e : Expression inputs) (W0 B : ℕ)
    (hLiteral : e.LiteralsBounded B) :
    e.rawWidthBudget W0 ≤ e.nodeCount * (W0 + B + 3) := by
  induction e with
  | literal q =>
      simp only [rawWidthBudget, nodeCount, one_mul]
      exact hLiteral.trans (by omega)
  | coordinate j => simp [rawWidthBudget, nodeCount]; omega
  | add a b ha hb | sub a b ha hb | mul a b ha hb | div a b ha hb =>
      have hA := ha hLiteral.1
      have hB := hb hLiteral.2
      simp only [rawWidthBudget, nodeCount]
      nlinarith
  | negate a ha =>
      have hA := ha hLiteral
      simp only [rawWidthBudget, nodeCount]
      nlinarith
  | maximum a b ha hb | minimum a b ha hb | leq a b ha hb | less a b ha hb | equal a b ha hb =>
      have hA := ha hLiteral.1
      have hB := hb hLiteral.2
      simp only [rawWidthBudget, nodeCount]
      exact max_le (by nlinarith) (by nlinarith)
  | select c a b hc ha hb =>
      have hC := hc hLiteral.1
      have hA := ha hLiteral.2.1
      have hB := hb hLiteral.2.2
      simp only [rawWidthBudget, nodeCount]
      exact max_le (by nlinarith) (max_le (by nlinarith) (by nlinarith))
  | circuit arity gates C hScoped args ih =>
      have hSum : (∑ j : Fin arity, (args j).rawWidthBudget W0) ≤
          (∑ j : Fin arity, (args j).nodeCount) * (W0 + B + 3) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum (fun j _ => ih j (hLiteral j))
      have hFold := foldr_max_le_sum_add_one
        (List.ofFn (fun j : Fin arity => (args j).rawWidthBudget W0))
      simp only [rawWidthBudget, nodeCount, List.sum_ofFn] at *
      nlinarith

/-- Every actual supplied Boolean-circuit gate is counted. -/
theorem operationCost_le_nodes (e : Expression inputs) (G : ℕ)
    (hCircuits : e.CircuitsBounded G) : e.operationCost ≤ e.nodeCount * (G + 1) := by
  induction e with
  | literal q | coordinate j => simp [operationCost, nodeCount]
  | add a b ha hb | sub a b ha hb | mul a b ha hb | div a b ha hb | maximum a b ha hb | minimum a b ha hb | leq a b ha hb | less a b ha hb | equal a b ha hb =>
      have hA := ha hCircuits.1
      have hB := hb hCircuits.2
      simp only [operationCost, nodeCount]
      nlinarith
  | negate a ha =>
      have hA := ha hCircuits
      simp only [operationCost, nodeCount]
      nlinarith
  | select c a b hc ha hb =>
      have hC := hc hCircuits.1
      have hA := ha hCircuits.2.1
      have hB := hb hCircuits.2.2
      simp only [operationCost, nodeCount]
      nlinarith
  | circuit arity gates C hScoped args ih =>
      have hSum : (∑ j : Fin arity, (args j).operationCost) ≤
          (∑ j : Fin arity, (args j).nodeCount) * (G + 1) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum (fun j _ => ih j (hCircuits.2 j))
      simp only [operationCost, nodeCount]
      nlinarith [hCircuits.1]

/-- Exact additive bound for a finite coordinate sum of expression trees. -/
theorem sum_fold_nodeCount (xs : List (Expression inputs)) :
    (xs.foldr Expression.add (.literal 0)).nodeCount =
      (xs.map Expression.nodeCount).sum + xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons e xs ih => simp [nodeCount, ih]; omega

/-- Max/min folds select already calculated raw operands. -/
theorem max_fold_nodeCount (xs : List (Expression inputs)) (q : ℚ) :
    (xs.foldr Expression.maximum (.literal q)).nodeCount =
      (xs.map Expression.nodeCount).sum + xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons e xs ih => simp [nodeCount, ih]; omega

theorem min_fold_nodeCount (xs : List (Expression inputs)) (q : ℚ) :
    (xs.foldr Expression.minimum (.literal q)).nodeCount =
      (xs.map Expression.nodeCount).sum + xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons e xs ih => simp [nodeCount, ih]; omega

end FairDivision.Optimization.RationalCircuitProgram.Expression
