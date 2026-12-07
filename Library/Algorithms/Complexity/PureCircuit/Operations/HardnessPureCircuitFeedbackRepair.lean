import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitFeedbackAddresses

/-!
# Repairing the unused companion value for the old-cycle lemmas

The final feedback circuit changes only the first NOT gate of each
free-root cycle. The mathematical purification and label lemmas were
proved for the preliminary cycle array. For a final assignment, set
each companion to the Boolean complement of its root if the root is
pure, and to garbage otherwise. This changes no root or downstream
wire. The two preliminary cycle gates then hold identically, so their
old-array lemmas can be reused once the unaffected-gate proof is wired.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Canonical companion value of an arbitrary three-valued root. -/
def repairedCompanion : PureValue → PureValue
  | .zero => .one
  | .one => .zero
  | .garbage => .garbage

/-- The canonical companion is the NOT of a pure root. -/
theorem repairedCompanion_firstNeg
    (root : PureValue) :
    (root = .zero → repairedCompanion root = .one) ∧
    (root = .one → repairedCompanion root = .zero) := by
  cases root <;> simp [repairedCompanion]

/-- The root is the NOT of its canonical companion whenever that
companion is pure. -/
theorem repairedCompanion_secondNeg
    (root : PureValue) :
    (repairedCompanion root = .zero → root = .one) ∧
    (repairedCompanion root = .one → root = .zero) := by
  cases root <;> simp [repairedCompanion]

/-- The old root/companion cycle is always satisfied after repairing
only the companion value. -/
theorem repairedCompanion_cycle_satisfied
    {wires : ℕ}
    (value : Fin wires → PureValue)
    (root companion : Fin wires)
    (hne : root ≠ companion)
    (repaired : Fin wires → PureValue)
    (hroot : repaired root = value root)
    (hcompanion : repaired companion =
      repairedCompanion (value root)) :
    (PureGate.neg root companion).IsSatisfied repaired ∧
      (PureGate.neg companion root).IsSatisfied repaired := by
  constructor
  · change (repaired root = .zero → repaired companion = .one) ∧
      (repaired root = .one → repaired companion = .zero)
    rw [hroot, hcompanion]
    exact repairedCompanion_firstNeg (value root)
  · change (repaired companion = .zero → repaired root = .one) ∧
      (repaired companion = .one → repaired root = .zero)
    rw [hroot, hcompanion]
    exact repairedCompanion_secondNeg (value root)

end FairDivision.FE.Hardness
