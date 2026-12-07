import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitComparatorGates
import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitNetworkInvariant
import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitSelectionSorted

/-!
# Concrete robust comparator-gate list for a fixed network

The constructor walks the manuscript's fixed comparator list. At each
step it appends the five actual Pure-Circuit gates and updates only the
two compared wire references. Every satisfying assignment of this gate
list induces exactly a `ComparatorRun`, so the existing checked bitonic
sorting proof applies without a semantic sorting premise.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Symbolic wire update after one five-gate comparator block. -/
def comparatorWireUpdate
    {K wires : ℕ}
    (g : ComparatorStep K)
    (before : Fin K → Fin wires)
    (out : Fin 5 → Fin wires) :
    Fin K → Fin wires := fun i =>
  if i = g.low then out 2
  else if i = g.high then out 4
  else before i

/-- A concrete list of five-gate blocks and the final symbolic wire
references after executing every comparator in order. -/
def comparatorNetworkConstruction
    {K wires : ℕ} :
    (steps : List (ComparatorStep K)) →
    (offset : ℕ) →
    (before : Fin K → Fin wires) →
    (out : ℕ → Fin 5 → Fin wires) →
    List (Fin 5 → PureGate wires) × (Fin K → Fin wires)
  | [], _, before, _ => ([], before)
  | g :: gs, offset, before, out =>
      let block := pureComparatorGate
        (before g.low) (before g.high) (out offset)
      let next := comparatorWireUpdate g before (out offset)
      let tail := comparatorNetworkConstruction gs (offset + 1) next out
      (block :: tail.1, tail.2)

/-- The constructor emits one block for every fixed comparator. -/
theorem comparatorNetworkConstruction_length
    {K wires : ℕ}
    (steps : List (ComparatorStep K))
    (offset : ℕ)
    (before : Fin K → Fin wires)
    (out : ℕ → Fin 5 → Fin wires) :
    (comparatorNetworkConstruction steps offset before out).1.length =
      steps.length := by
  induction steps generalizing offset before with
  | nil => rfl
  | cons g gs ih =>
      simp [comparatorNetworkConstruction,
        ih (offset + 1)
          (comparatorWireUpdate g before (out offset))]

/-- Satisfying all gates of the actual finite block list produces a
robust comparator run from the input wires to the final output wires. -/
theorem comparatorNetworkConstruction_run
    {K wires : ℕ}
    (steps : List (ComparatorStep K))
    (offset : ℕ)
    (before : Fin K → Fin wires)
    (out : ℕ → Fin 5 → Fin wires)
    (value : Fin wires → PureValue)
    (hsat : ∀ block ∈
      (comparatorNetworkConstruction steps offset before out).1,
      ∀ slot : Fin 5, (block slot).IsSatisfied value) :
    ComparatorRun steps
      (fun i => value (before i))
      (fun i => value
        ((comparatorNetworkConstruction steps offset before out).2 i)) := by
  induction steps generalizing offset before with
  | nil =>
      exact ComparatorRun.nil _
  | cons g gs ih =>
      let block := pureComparatorGate
        (before g.low) (before g.high) (out offset)
      let next := comparatorWireUpdate g before (out offset)
      have hhead : ∀ slot : Fin 5,
          (block slot).IsSatisfied value := by
        intro slot
        exact hsat block (by
          simp [comparatorNetworkConstruction, block]) slot
      have htail : ∀ tailBlock ∈
          (comparatorNetworkConstruction gs (offset + 1) next out).1,
          ∀ slot : Fin 5, (tailBlock slot).IsSatisfied value := by
        intro tailBlock hmem slot
        apply hsat tailBlock
        simp [comparatorNetworkConstruction, next, hmem]
      have hcmp := pureComparatorGate_correct value
        (before g.low) (before g.high) (out offset) hhead
      have hstep : g.ActualStep
          (fun i => value (before i))
          (fun i => value (next i)) := by
        refine ⟨?_, ?_, ?_⟩
        · simpa [next, comparatorWireUpdate] using hcmp.1
        · simpa [next, comparatorWireUpdate,
            g.distinct.symm] using hcmp.2
        · intro i hlow hhigh
          simp [next, comparatorWireUpdate, hlow, hhigh]
      have hrun := ih (offset + 1) next htail
      change ComparatorRun (g :: gs)
        (fun i => value (before i))
        (fun i => value
          ((comparatorNetworkConstruction gs (offset + 1) next out).2 i))
      exact ComparatorRun.cons hstep hrun

end FairDivision.FE.Hardness

namespace FairDivision.FE.Hardness

/-- The concrete gate list for the fixed bitonic network yields the exact
zero-prefix and one-suffix facts consumed by the paper's selection stage. -/
theorem paperBitonicConcreteGates_pure_prefix_suffix
    {K wires : ℕ}
    (before : Fin K → Fin wires)
    (out : ℕ → Fin 5 → Fin wires)
    (value : Fin wires → PureValue)
    (hsat : ∀ block ∈
      (comparatorNetworkConstruction
        (paperBitonicSteps K) 0 before out).1,
      ∀ slot : Fin 5, (block slot).IsSatisfied value) :
    let inputValues : Fin K → PureValue :=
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
      sortedValues j = .one) := by
  have hrun := comparatorNetworkConstruction_run
    (paperBitonicSteps K) 0 before out value hsat
  exact hrun.paperBitonicSteps_pure_prefix_suffix

end FairDivision.FE.Hardness
