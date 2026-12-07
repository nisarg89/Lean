import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitComparatorNetworkGates
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterScheduleWords
import Mathlib.Tactic

/-!
# Exact current-wire state before each sorter comparator

The existing finite gate constructor recursively threads a symbolic
wire map through the checked comparator list.  This file exposes its
state at an arbitrary step, so the physical per-step RAM proof can be
instantiated with the exact five gates at that step.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerSorterNetworkState

/-- The wire map immediately before step `index` of a comparator list.
Indices past the list return its final map. -/
def wireStateAt
    {K wires : ℕ} :
    (steps : List (ComparatorStep K)) →
    (offset : ℕ) →
    (before : Fin K → Fin wires) →
    (out : ℕ → Fin 5 → Fin wires) →
    (index : ℕ) →
    (Fin K → Fin wires)
  | [], _, before, _, _ => before
  | _ :: _, _, before, _, 0 => before
  | g :: gs, offset, before, out, index + 1 =>
      wireStateAt gs (offset + 1)
        (comparatorWireUpdate g before (out offset))
        out index

/-- The first step starts at the initial wire map. -/
theorem wireStateAt_zero
    {K wires : ℕ}
    (steps : List (ComparatorStep K))
    (offset : ℕ)
    (before : Fin K → Fin wires)
    (out : ℕ → Fin 5 → Fin wires) :
    wireStateAt steps offset before out 0 =
      before := by
  cases steps <;> rfl

/-- At every valid step, the recursively constructed gate block is
precisely the five-gate comparator on the current wire references. -/
theorem construction_block_at
    {K wires : ℕ}
    (steps : List (ComparatorStep K))
    (offset : ℕ)
    (before : Fin K → Fin wires)
    (out : ℕ → Fin 5 → Fin wires)
    (step : Fin steps.length) :
    let g := steps.get step
    let current := wireStateAt steps offset
      before out step.val
    let blocks :=
      (comparatorNetworkConstruction
        steps offset before out).1
    blocks.get
      ⟨step.val, by
        simpa only [blocks, comparatorNetworkConstruction_length]
          using step.isLt⟩ =
      pureComparatorGate
        (current g.low)
        (current g.high)
        (out (offset + step.val)) := by
  induction steps generalizing offset before with
  | nil => exact Fin.elim0 step
  | cons g gs ih =>
      cases step using Fin.cases with
      | zero =>
          simp [comparatorNetworkConstruction,
            wireStateAt]
      | succ tail =>
          simpa [comparatorNetworkConstruction,
            wireStateAt, Nat.add_assoc, Nat.add_comm 1 tail.val]
            using ih (offset + 1)
              (comparatorWireUpdate g before
                (out offset)) tail

/-- The last state is the final symbolic map already returned by the
manuscript constructor. -/
theorem wireStateAt_final
    {K wires : ℕ}
    (steps : List (ComparatorStep K))
    (offset : ℕ)
    (before : Fin K → Fin wires)
    (out : ℕ → Fin 5 → Fin wires) :
    wireStateAt steps offset before out
      steps.length =
      (comparatorNetworkConstruction
        steps offset before out).2 := by
  induction steps generalizing offset before with
  | nil => rfl
  | cons g gs ih =>
      simpa [comparatorNetworkConstruction,
        wireStateAt] using
          ih (offset + 1)
            (comparatorWireUpdate g before
              (out offset))

/-- The constructor's current state advances by exactly the same
`comparatorWireUpdate` performed by the physical two-store command. -/
theorem wireStateAt_succ
    {K wires : ℕ}
    (steps : List (ComparatorStep K))
    (offset : ℕ)
    (before : Fin K → Fin wires)
    (out : ℕ → Fin 5 → Fin wires)
    (step : Fin steps.length) :
    wireStateAt steps offset before out
      (step.val + 1) =
      comparatorWireUpdate
        (steps.get step)
        (wireStateAt steps offset before
          out step.val)
        (out (offset + step.val)) := by
  induction steps generalizing offset before with
  | nil => exact Fin.elim0 step
  | cons g gs ih =>
      cases step using Fin.cases with
      | zero =>
          simp [wireStateAt, wireStateAt_zero]
      | succ tail =>
          simpa [wireStateAt, Nat.add_assoc, Nat.add_comm 1 tail.val]
            using ih (offset + 1)
              (comparatorWireUpdate g before
                (out offset)) tail

end StrongSpernerSorterNetworkState
end FairDivision.FE.Hardness
