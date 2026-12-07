import FairDivision.Computation.Optimization.Flow.DirectedIncidenceCut

/-!
# Standard form of a bounded rational multigraph flow

One nonnegative variable represents each arc amount and one represents its
unused integer capacity. Conservation rows are directed incidence; a
capacity row says `amount + slack = capacity`. This form will let us reuse
the compiled finite LP basic-point theorem instead of developing another
vertex-existence theorem.


-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Flow amount and upper-capacity slack columns. -/
inductive BoundedFlowColumn (E : Type*) where
  | arc (e : E)
  | slack (e : E)
  deriving DecidableEq, Fintype

/-- The two column classes are a sum type, for Mathlib's finite-sum API. -/
def boundedFlowColumnEquivSum (E : Type*) :
    BoundedFlowColumn E ≃ E ⊕ E where
  toFun
    | .arc e => .inl e
    | .slack e => .inr e
  invFun
    | .inl e => .arc e
    | .inr e => .slack e
  left_inv := by intro col; cases col <;> rfl
  right_inv := by intro col; cases col <;> rfl

/-- Sum over flow and slack columns using the library sum-type identity. -/
theorem boundedFlowColumn_sum {E : Type*} [Fintype E]
    (f : BoundedFlowColumn E → ℚ) :
    (∑ col : BoundedFlowColumn E, f col) =
      (∑ e : E, f (.arc e)) + (∑ e : E, f (.slack e)) := by
  calc
    (∑ col : BoundedFlowColumn E, f col) =
        ∑ s : E ⊕ E, f ((boundedFlowColumnEquivSum E).symm s) :=
      ((boundedFlowColumnEquivSum E).symm.sum_comp f).symm
    _ = (∑ e : E, f (.arc e)) + (∑ e : E, f (.slack e)) := by
      simp [Fintype.sum_sum_type, boundedFlowColumnEquivSum]

/-- Vertex balance and per-arc capacity rows. -/
inductive BoundedFlowRow (V E : Type*) where
  | balance (v : V)
  | capacity (e : E)
  deriving DecidableEq, Fintype

/-- Equality matrix of the finite bounded-flow standard form. -/
def boundedFlowStandardA {V E : Type*} [DecidableEq V] [DecidableEq E]
    (tail head : E → V)
    (row : BoundedFlowRow V E) (col : BoundedFlowColumn E) : ℚ :=
  match row, col with
  | .balance v, .arc e => directedIncidenceRat tail head v e
  | .balance _, .slack _ => 0
  | .capacity e, .arc e' => if e = e' then 1 else 0
  | .capacity e, .slack e' => if e = e' then 1 else 0

/-- Integer balance and capacity data, viewed as rational RHS entries. -/
def boundedFlowStandardB {V E : Type*}
    (supply : V → ℤ) (cap : E → ℕ) : BoundedFlowRow V E → ℚ
  | .balance v => supply v
  | .capacity e => cap e

/-- Arbitrary rational arc costs, with zero cost for capacity slack. -/
def boundedFlowStandardCost {E : Type*}
    (cost : E → ℚ) : BoundedFlowColumn E → ℚ
  | .arc e => cost e
  | .slack _ => 0

/-- Standard-form vector associated to a bounded rational arc flow. -/
def boundedFlowStandardOfFlow {E : Type*}
    (cap : E → ℕ) (f : E → ℚ) : BoundedFlowColumn E → ℚ
  | .arc e => f e
  | .slack e => (cap e : ℚ) - f e

/-- Project a standard-form vector to its arc amounts. -/
def boundedFlowOfStandard {E : Type*}
    (x : BoundedFlowColumn E → ℚ) : E → ℚ :=
  fun e => x (.arc e)

/-- The projection recovers every arc amount. -/
theorem boundedFlowOfStandard_ofFlow {E : Type*}
    (cap : E → ℕ) (f : E → ℚ) :
    boundedFlowOfStandard (boundedFlowStandardOfFlow cap f) = f := by
  funext e
  rfl

/-- Rational bounded flow, before adding an objective. -/
def BoundedRationalFlowFeasible {V E : Type*}
    [DecidableEq V] [Fintype E]
    (tail head : E → V) (supply : V → ℤ) (cap : E → ℕ)
    (f : E → ℚ) : Prop :=
  (∀ e, 0 ≤ f e ∧ f e ≤ (cap e : ℚ)) ∧
  ∀ v : V, (∑ e : E,
    directedIncidenceRat tail head v e * f e) = (supply v : ℚ)

/-- The typed finite standard-form feasibility predicate. -/
def BoundedFlowStandardFeasible {V E : Type*}
    [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (supply : V → ℤ) (cap : E → ℕ)
    (x : BoundedFlowColumn E → ℚ) : Prop :=
  (∀ col, 0 ≤ x col) ∧
  ∀ row : BoundedFlowRow V E,
    (∑ col : BoundedFlowColumn E,
      boundedFlowStandardA tail head row col * x col) =
      boundedFlowStandardB supply cap row

/-- A feasible rational bounded flow yields a feasible nonnegative
arc-and-slack standard-form vector. -/
theorem boundedFlowStandardOfFlow_feasible {V E : Type*}
    [DecidableEq V] [Fintype E] [DecidableEq E]
    (tail head : E → V) (supply : V → ℤ) (cap : E → ℕ)
    (f : E → ℚ)
    (hf : BoundedRationalFlowFeasible tail head supply cap f) :
    BoundedFlowStandardFeasible tail head supply cap
      (boundedFlowStandardOfFlow cap f) := by
  classical
  constructor
  · intro col
    cases col with
    | arc e => exact (hf.1 e).1
    | slack e => exact sub_nonneg.mpr (hf.1 e).2
  · intro row
    cases row with
    | balance v =>
        change (∑ col : BoundedFlowColumn E,
          boundedFlowStandardA tail head (.balance v) col *
            boundedFlowStandardOfFlow cap f col) = (supply v : ℚ)
        rw [boundedFlowColumn_sum]
        simpa [boundedFlowStandardA, boundedFlowStandardOfFlow] using hf.2 v
    | capacity e =>
        change (∑ col : BoundedFlowColumn E,
          boundedFlowStandardA tail head (.capacity e) col *
            boundedFlowStandardOfFlow cap f col) = (cap e : ℚ)
        rw [boundedFlowColumn_sum]
        simp [boundedFlowStandardA, boundedFlowStandardOfFlow]

/-- Every feasible arc-and-slack vector projects to a feasible bounded
rational flow. -/
theorem boundedFlowOfStandard_feasible {V E : Type*}
    [DecidableEq V] [Fintype E] [DecidableEq E]
    (tail head : E → V) (supply : V → ℤ) (cap : E → ℕ)
    (x : BoundedFlowColumn E → ℚ)
    (hx : BoundedFlowStandardFeasible tail head supply cap x) :
    BoundedRationalFlowFeasible tail head supply cap
      (boundedFlowOfStandard x) := by
  classical
  constructor
  · intro e
    have hcap := hx.2 (.capacity e)
    change (∑ col : BoundedFlowColumn E,
      boundedFlowStandardA tail head (.capacity e) col * x col) =
      (cap e : ℚ) at hcap
    rw [boundedFlowColumn_sum] at hcap
    have hcap' : x (.arc e) + x (.slack e) = (cap e : ℚ) := by
      simpa [boundedFlowStandardA] using hcap
    exact ⟨hx.1 (.arc e), by
      have hslack := hx.1 (.slack e)
      change 0 ≤ x (.slack e) at hslack
      change x (.arc e) ≤ (cap e : ℚ)
      linarith⟩
  · intro v
    have hbal := hx.2 (.balance v)
    change (∑ col : BoundedFlowColumn E,
      boundedFlowStandardA tail head (.balance v) col * x col) =
      (supply v : ℚ) at hbal
    rw [boundedFlowColumn_sum] at hbal
    simpa [boundedFlowStandardA, boundedFlowOfStandard] using hbal

/-- Rational objective of a costed arc flow. -/
def boundedFlowObjective {E : Type*} [Fintype E]
    (cost f : E → ℚ) : ℚ :=
  ∑ e : E, cost e * f e

/-- The standard-form cost evaluates to the original arc cost. -/
theorem boundedFlowStandard_cost {E : Type*} [Fintype E]
    (cost : E → ℚ) (x : BoundedFlowColumn E → ℚ) :
    (∑ col : BoundedFlowColumn E,
      boundedFlowStandardCost cost col * x col) =
      boundedFlowObjective cost (boundedFlowOfStandard x) := by
  rw [boundedFlowColumn_sum]
  simp [boundedFlowStandardCost, boundedFlowObjective,
    boundedFlowOfStandard]

end FairDivision.Optimization
