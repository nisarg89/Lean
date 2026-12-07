import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitParallelSorterProducerCore

/-!
# Exact producer outputs of the comparator network

The `k`th comparator in the recursive block list always writes its
five wires at offset `offset+k`. The finite array flattens those blocks
without changing their output tags. This supplies the output side of
the parallel sorter's producer proof.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Every slot in the `k`th recursive comparator block writes the
corresponding `out` wire at that step's absolute offset. -/
theorem comparatorNetworkConstruction_block_outputs
    {K wires : ℕ}
    (steps : List (ComparatorStep K))
    (offset : ℕ)
    (before : Fin K → Fin wires)
    (out : ℕ → Fin 5 → Fin wires)
    (k : Fin steps.length) (slot : Fin 5) :
    let blocks :=
      (comparatorNetworkConstruction steps offset before out).1
    (blocks.get ⟨k.val, by
      simpa only [blocks, comparatorNetworkConstruction_length] using
        k.isLt⟩ slot).outputs =
      {out (offset + k.val) slot} := by
  induction steps generalizing offset before with
  | nil => exact Fin.elim0 k
  | cons g gs ih =>
      refine Fin.cases ?_ ?_ k
      · change (pureComparatorGate (before g.low) (before g.high)
          (out offset) slot).outputs = {out offset slot}
        exact pureComparatorGate_outputs _ _ _ _
      · intro tail
        change (((comparatorNetworkConstruction gs (offset + 1)
          (comparatorWireUpdate g before (out offset)) out).1).get
            ⟨tail.val, by
              simpa only [comparatorNetworkConstruction_length] using
                tail.isLt⟩ slot).outputs =
          {out (offset + (tail.val + 1)) slot}
        simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          ih (offset + 1)
            (comparatorWireUpdate g before (out offset))
            tail

/-- Every finite gate address `(step,slot)` has the explicit singleton
output of that comparator block. -/
theorem comparatorNetworkCircuit_gate_outputs
    {K wires : ℕ}
    (steps : List (ComparatorStep K))
    (before : Fin K → Fin wires)
    (out : ℕ → Fin 5 → Fin wires)
    (step : Fin steps.length) (slot : Fin 5) :
    ((comparatorNetworkCircuit steps before out).gate
      (finProdFinEquiv (step, slot))).outputs =
      {out step.val slot} := by
  rw [comparatorNetworkCircuit_gate]
  simpa using comparatorNetworkConstruction_block_outputs
    steps 0 before out step slot

/-- A tagged parallel-sorter gate produces exactly the wire with the
same coordinate, comparator-step, and slot tag. -/
theorem parallelSorterRawCircuit_new_outputs
    {oldWires oldGates N K : ℕ}
    (hOld : 0 < oldWires)
    (base : PureCircuit oldWires oldGates)
    (labelWire : Fin N → Fin K → Fin oldWires)
    (coordinate : Fin N)
    (step : Fin (paperSorterSteps K))
    (slot : Fin 5) :
    ((parallelSorterRawCircuit hOld base labelWire).gate
      (parallelSorterGateCode oldGates N K
        (.inr ((coordinate, step), slot)))).outputs =
      {parallelSorterFreshWire coordinate step slot} := by
  rw [parallelSorterRawCircuit_sorter_gate]
  have hout := comparatorNetworkCircuit_gate_outputs
    (paperBitonicSteps K)
    (parallelSorterBefore labelWire coordinate)
    (parallelSorterOutputWire hOld coordinate)
    (show Fin (paperBitonicSteps K).length from step) slot
  simpa only [parallelSorterOutputWire, dif_pos step.isLt] using hout

end FairDivision.FE.Hardness
