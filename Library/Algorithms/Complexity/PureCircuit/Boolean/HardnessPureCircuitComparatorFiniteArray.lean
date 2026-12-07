import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitComparatorGateList
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod

/-!
# Finite Pure-Circuit gate array for a fixed comparator network

The five gates in every checked comparator block are indexed by
`Fin steps.length × Fin 5` and flattened through Mathlib's constructive
finite-product equivalence. The array has exactly `5 * steps.length`
entries. Any solution to it induces the robust sorted output relation.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The actual `PureCircuit` gate array for a symbolic comparator
network and its named input/output wires. -/
def comparatorNetworkCircuit
    {K wires : ℕ}
    (steps : List (ComparatorStep K))
    (before : Fin K → Fin wires)
    (out : ℕ → Fin 5 → Fin wires) :
    PureCircuit wires (steps.length * 5) where
  gate address :=
    let index : Fin steps.length × Fin 5 :=
      finProdFinEquiv.symm address
    let blocks := (comparatorNetworkConstruction
      steps 0 before out).1
    let blockIndex : Fin blocks.length :=
      ⟨index.1.val, by
        simpa only [blocks, comparatorNetworkConstruction_length] using
          index.1.isLt⟩
    (blocks.get blockIndex) index.2

/-- Each selected `(step, slot)` address is exactly its gate in the
constructed finite block list. -/
theorem comparatorNetworkCircuit_gate
    {K wires : ℕ}
    (steps : List (ComparatorStep K))
    (before : Fin K → Fin wires)
    (out : ℕ → Fin 5 → Fin wires)
    (step : Fin steps.length)
    (slot : Fin 5) :
    (comparatorNetworkCircuit steps before out).gate
      (finProdFinEquiv (step, slot)) =
    let blocks := (comparatorNetworkConstruction
      steps 0 before out).1
    blocks.get ⟨step.val, by
      simpa only [blocks, comparatorNetworkConstruction_length] using step.isLt⟩ slot := by
  simp only [comparatorNetworkCircuit, Equiv.symm_apply_apply] <;> rfl

/-- Satisfaction of the finite array implies satisfaction of every
block gate in the concrete comparator list. -/
theorem comparatorNetworkCircuit_blocks_satisfied
    {K wires : ℕ}
    (steps : List (ComparatorStep K))
    (before : Fin K → Fin wires)
    (out : ℕ → Fin 5 → Fin wires)
    (value : Fin wires → PureValue)
    (hvalue : (comparatorNetworkCircuit steps before out).IsSolution value) :
    ∀ block ∈
      (comparatorNetworkConstruction steps 0 before out).1,
      ∀ slot : Fin 5, (block slot).IsSatisfied value := by
  intro block hblock slot
  let blocks := (comparatorNetworkConstruction steps 0 before out).1
  obtain ⟨index, hindex⟩ := List.mem_iff_get.mp hblock
  let step : Fin steps.length :=
    ⟨index.val, by
      simpa [blocks, comparatorNetworkConstruction_length] using
        index.isLt⟩
  have hgate := hvalue (finProdFinEquiv (step, slot))
  rw [comparatorNetworkCircuit_gate] at hgate
  have hsame :
      blocks.get ⟨step.val, by
        simpa only [blocks, comparatorNetworkConstruction_length] using step.isLt⟩ =
        block := by
    simpa [blocks, step] using hindex
  exact (congrArg (fun b : Fin 5 → PureGate wires =>
    (b slot).IsSatisfied value) hsame).mp hgate

/-- The finite Pure-Circuit implementation of the paper's fixed
bitonic sorter has a polynomial gate count and the exact robust
zero-prefix/one-suffix output property. -/
theorem paperBitonicCircuit_correct
    {K wires : ℕ}
    (before : Fin K → Fin wires)
    (out : ℕ → Fin 5 → Fin wires)
    (value : Fin wires → PureValue)
    (hvalue : (comparatorNetworkCircuit
      (paperBitonicSteps K) before out).IsSolution value) :
    (paperBitonicSteps K).length * 5 ≤ K ^ 3 * 5 ∧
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
  · exact Nat.mul_le_mul_right 5
      (paperBitonicSteps_length_le_cube K)
  · exact paperBitonicConcreteGates_pure_prefix_suffix
      before out value
      (comparatorNetworkCircuit_blocks_satisfied
        (paperBitonicSteps K) before out value hvalue)

end FairDivision.FE.Hardness
