import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitComparatorNetworkGates
import Mathlib.Tactic

/-!
# Flat finite gate list for the fixed robust sorting network

Each comparator block is flattened to its five actual Pure-Circuit
gates. The emitted list has exactly five times as many gates as the
checked bitonic comparator list, hence polynomial length. Satisfaction
of the flat list implies the manuscript's sorting guarantee.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Flatten every concrete comparator block in execution order. -/
def comparatorNetworkGateList
    {K wires : ℕ}
    (steps : List (ComparatorStep K))
    (offset : ℕ)
    (before : Fin K → Fin wires)
    (out : ℕ → Fin 5 → Fin wires) :
    List (PureGate wires) :=
  (comparatorNetworkConstruction steps offset before out).1.flatMap
    (fun block => List.ofFn block)

/-- The flat gate count is exactly five times the comparator count. -/
theorem comparatorNetworkGateList_length
    {K wires : ℕ}
    (steps : List (ComparatorStep K))
    (offset : ℕ)
    (before : Fin K → Fin wires)
    (out : ℕ → Fin 5 → Fin wires) :
    (comparatorNetworkGateList steps offset before out).length =
      5 * steps.length := by
  simp [comparatorNetworkGateList,
    comparatorNetworkConstruction_length, Nat.mul_comm]

/-- Satisfaction of the actual flat gate list implies satisfaction
of every local comparator block in that list. -/
theorem comparatorNetworkGateList_blocks_satisfied
    {K wires : ℕ}
    (steps : List (ComparatorStep K))
    (offset : ℕ)
    (before : Fin K → Fin wires)
    (out : ℕ → Fin 5 → Fin wires)
    (value : Fin wires → PureValue)
    (hsat : ∀ gate ∈
      comparatorNetworkGateList steps offset before out,
      gate.IsSatisfied value) :
    ∀ block ∈
      (comparatorNetworkConstruction steps offset before out).1,
      ∀ slot : Fin 5, (block slot).IsSatisfied value := by
  intro block hblock slot
  apply hsat (block slot)
  apply List.mem_flatMap.mpr
  refine ⟨block, hblock, ?_⟩
  exact List.mem_ofFn.mpr ⟨slot, rfl⟩

/-- The actual flat finite gate list for the manuscript's bitonic
sorter has a cubic comparator bound and a robust sorted output. -/
theorem paperBitonicGateList_correct
    {K wires : ℕ}
    (before : Fin K → Fin wires)
    (out : ℕ → Fin 5 → Fin wires)
    (value : Fin wires → PureValue)
    (hsat : ∀ gate ∈
      comparatorNetworkGateList (paperBitonicSteps K) 0 before out,
      gate.IsSatisfied value) :
    (comparatorNetworkGateList
      (paperBitonicSteps K) 0 before out).length ≤ 5 * K ^ 3 ∧
    (let inputValues : Fin K → PureValue :=
        fun i => value (before i)
     let sortedValues : Fin K → PureValue :=
        fun i => value
          ((comparatorNetworkConstruction
            (paperBitonicSteps K) 0 before out).2 i)
     (∀ j : Fin K,
       j.val < (Finset.univ.filter
         (fun q : Fin K => inputValues q = .zero)).card →
       sortedValues j = .zero) ∧
     (∀ j : Fin K,
       K - (Finset.univ.filter
         (fun q : Fin K => inputValues q = .one)).card ≤ j.val →
       sortedValues j = .one)) := by
  constructor
  · rw [comparatorNetworkGateList_length]
    exact Nat.mul_le_mul_left 5
      (paperBitonicSteps_length_le_cube K)
  · exact paperBitonicConcreteGates_pure_prefix_suffix
      before out value
      (comparatorNetworkGateList_blocks_satisfied
        (paperBitonicSteps K) 0 before out value hsat)

end FairDivision.FE.Hardness
