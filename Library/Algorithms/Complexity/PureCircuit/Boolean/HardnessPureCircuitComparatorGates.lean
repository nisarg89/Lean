import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitComparator
import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitBoolBlockLocalWF
import Mathlib.Tactic

/-!
# Concrete Pure-Circuit gates for one robust sorter comparator

Two NOT gates and a NOR implement robust minimum; a NOR and a NOT
implement robust maximum. The proof uses only the forced parts of the
three-valued gate relations, matching the manuscript's Sorting Lemma.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Forced Pure-Circuit gates implement the robust three-valued AND
relation, including when the other input is garbage. -/
theorem pureComparatorAnd_robust
    {wires : ℕ} (x : Fin wires → PureValue)
    (left right negLeft negRight output : Fin wires)
    (hnegLeft : (PureGate.neg left negLeft).IsSatisfied x)
    (hnegRight : (PureGate.neg right negRight).IsSatisfied x)
    (hnor : (PureGate.nor negLeft negRight output).IsSatisfied x) :
    RobustAnd (x left) (x right) (x output) := by
  constructor
  · intro hzero
    rcases hzero with hl | hr
    · have hneg : x negLeft = .one := hnegLeft.1 hl
      exact hnor.2 (Or.inl hneg)
    · have hneg : x negRight = .one := hnegRight.1 hr
      exact hnor.2 (Or.inr hneg)
  · intro hl hr
    have hnl : x negLeft = .zero := hnegLeft.2 hl
    have hnr : x negRight = .zero := hnegRight.2 hr
    exact hnor.1 hnl hnr

/-- NOR followed by NOT implements robust three-valued OR. -/
theorem pureComparatorOr_robust
    {wires : ℕ} (x : Fin wires → PureValue)
    (left right middle output : Fin wires)
    (hnor : (PureGate.nor left right middle).IsSatisfied x)
    (hneg : (PureGate.neg middle output).IsSatisfied x) :
    RobustOr (x left) (x right) (x output) := by
  constructor
  · intro hone
    have hm : x middle = .zero := hnor.2 hone
    exact hneg.1 hm
  · intro hl hr
    have hm : x middle = .one := hnor.1 hl hr
    exact hneg.2 hm

/-- The five actual comparator gates, with five fresh output wires. -/
def pureComparatorGate
    {wires : ℕ}
    (left right : Fin wires)
    (out : Fin 5 → Fin wires) :
    Fin 5 → PureGate wires := fun slot =>
  if slot = 0 then .neg left (out 0)
  else if slot = 1 then .neg right (out 1)
  else if slot = 2 then .nor (out 0) (out 1) (out 2)
  else if slot = 3 then .nor left right (out 3)
  else .neg (out 3) (out 4)

/-- Each comparator gate produces exactly its named output wire. -/
theorem pureComparatorGate_outputs
    {wires : ℕ}
    (left right : Fin wires)
    (out : Fin 5 → Fin wires)
    (slot : Fin 5) :
    (pureComparatorGate left right out slot).outputs =
      {out slot} := by
  fin_cases slot <;>
    simp [pureComparatorGate, PureGate.outputs]

/-- Fresh distinct output wires and distinct input positions give the
local port condition required by the Pure-Circuit source class. -/
theorem pureComparatorGate_wellFormed
    {wires : ℕ}
    (left right : Fin wires)
    (out : Fin 5 → Fin wires)
    (hout : Function.Injective out)
    (hlr : left ≠ right)
    (hleft : ∀ slot, left ≠ out slot)
    (hright : ∀ slot, right ≠ out slot) :
    ∀ slot : Fin 5,
      (pureComparatorGate left right out slot).WellFormed := by
  have hdistinct : ∀ s t : Fin 5, s ≠ t → out s ≠ out t := by
    intro s t hst
    exact fun h => hst (hout h)
  intro slot
  fin_cases slot <;>
    simp [pureComparatorGate, PureGate.WellFormed,
      hlr, hleft, hright, hdistinct]

/-- The actual five gate relations imply the two robust comparator
relations used by the Sorting Lemma. -/
theorem pureComparatorGate_correct
    {wires : ℕ}
    (x : Fin wires → PureValue)
    (left right : Fin wires)
    (out : Fin 5 → Fin wires)
    (hsat : ∀ slot : Fin 5,
      (pureComparatorGate left right out slot).IsSatisfied x) :
    RobustAnd (x left) (x right) (x (out 2)) ∧
      RobustOr (x left) (x right) (x (out 4)) := by
  have h0 : (PureGate.neg left (out 0)).IsSatisfied x := by
    simpa [pureComparatorGate] using hsat 0
  have h1 : (PureGate.neg right (out 1)).IsSatisfied x := by
    simpa [pureComparatorGate] using hsat 1
  have h2 : (PureGate.nor (out 0) (out 1) (out 2)).IsSatisfied x := by
    simpa [pureComparatorGate] using hsat 2
  have h3 : (PureGate.nor left right (out 3)).IsSatisfied x := by
    simpa [pureComparatorGate] using hsat 3
  have h4 : (PureGate.neg (out 3) (out 4)).IsSatisfied x := by
    simpa [pureComparatorGate] using hsat 4
  exact ⟨pureComparatorAnd_robust x left right
    (out 0) (out 1) (out 2) h0 h1 h2,
    pureComparatorOr_robust x left right
      (out 3) (out 4) h3 h4⟩

end FairDivision.FE.Hardness
