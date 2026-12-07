import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitSource

/-!
# One robust comparator in DFHM's Pure-Circuit sorting stage

The ideal sorting network compares `0 < garbage < 1`. Its real AND/OR
replacement only needs to agree where an ideal intermediate value is pure.
The complete fixed comparator network and its size proof are separate.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Robust three-valued AND semantics used in the sorting stage. -/
def RobustAnd (a b output : PureValue) : Prop :=
  (a = .zero ∨ b = .zero → output = .zero) ∧
  (a = .one → b = .one → output = .one)

/-- Robust three-valued OR semantics used in the sorting stage. -/
def RobustOr (a b output : PureValue) : Prop :=
  (a = .one ∨ b = .one → output = .one) ∧
  (a = .zero → b = .zero → output = .zero)

/-- The minimum under `zero < garbage < one`. -/
def idealMin : PureValue → PureValue → PureValue
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, .one => .one
  | _, _ => .garbage

/-- The maximum under `zero < garbage < one`. -/
def idealMax : PureValue → PureValue → PureValue
  | .one, _ => .one
  | _, .one => .one
  | .zero, .zero => .zero
  | _, _ => .garbage

/-- Agreement is required only when the ideal value is a pure bit. -/
def PureAgreement (ideal actual : PureValue) : Prop :=
  (ideal = .zero → actual = .zero) ∧
  (ideal = .one → actual = .one)

/-- An AND/OR comparator preserves agreement with the ideal network at
all pure intermediate outputs. This is the induction step of DFHM's
Sorting Lemma. -/
theorem robustComparator_preserves_pure
    (idealA idealB actualA actualB actualMin actualMax : PureValue)
    (hA : PureAgreement idealA actualA)
    (hB : PureAgreement idealB actualB)
    (hAnd : RobustAnd actualA actualB actualMin)
    (hOr : RobustOr actualA actualB actualMax) :
    PureAgreement (idealMin idealA idealB) actualMin ∧
    PureAgreement (idealMax idealA idealB) actualMax := by
  cases idealA <;> cases idealB <;>
    simp_all [PureAgreement, idealMin, idealMax, RobustAnd, RobustOr]

end FairDivision.FE.Hardness
