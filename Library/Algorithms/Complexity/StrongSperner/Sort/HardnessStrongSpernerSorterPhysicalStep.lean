import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterNumericAddresses
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterComparatorStepRAM
import Mathlib.Tactic

/-!
# Concrete paper-sorter instantiation of the physical comparator step

This discharges the generic gate-identity and address hypotheses of the
RAM comparator transition using the actual finite tagged sorter
circuit.  It is the bridge from the paper's semantic gate constructor
to its source-level descriptor producer.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerSorterPhysicalStep

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerSorterNetworkState
open StrongSpernerSorterNumericAddresses
open StrongSpernerSorterComparatorStepRAM
open StrongSpernerSorterFreshWiresRAM
open StrongSpernerSorterStepLoadRAM
open StrongSpernerSorterScheduleWords
open StrongSpernerDescriptorCellStoreRAM

/-- At one concrete comparator of the parallel source, the fixed RAM
step emits the exact five descriptors and the exact next wire map. -/
theorem emitParallelSorterStep_spec
    {oldWires oldGates N K B : ℕ}
    (hOld : 0 < oldWires)
    (base : PureCircuit oldWires oldGates)
    (labelWire : Fin N → Fin K →
      Fin oldWires)
    (coordinate : Fin N)
    (step : Fin (paperSorterSteps K))
    (hB : 5 < B)
    (hK : K < B)
    (hsteps : paperSorterSteps K < B)
    (hWires :
      oldWires + (N * paperSorterSteps K) * 5 < B)
    (hGates :
      oldGates + (N * paperSorterSteps K) * 5 < B) :
    let C := parallelSorterRawCircuit hOld
      base labelWire
    let before := wireStateAt
      (paperBitonicSteps K) 0
      (parallelSorterBefore labelWire coordinate)
      (parallelSorterOutputWire hOld coordinate)
      step.val
    let out := parallelSorterOutputWire
      hOld coordinate step.val
    let start := sorterGateBase oldGates N K
      coordinate.val step.val
    let coordinateBase :=
      oldWires +
        5 * paperSorterSteps K * coordinate.val
    Spec B
      (fun σ =>
        ScheduleArrays K σ ∧
        WireMapArray before σ ∧
        σ.vars "sorter.step" = step.val ∧
        σ.vars "sorter.coordinateBase" =
          coordinateBase ∧
        σ.vars "sorter.slot.limit" = 5 ∧
        σ.vars "sorter.zero" = 0 ∧
        σ.vars "source.gate.i" = start ∧
        DescriptorPrefixes C start σ)
      emitSorterComparatorStep
      (fun σ τ =>
        ScheduleArrays K τ ∧
        WireMapArray
          (comparatorWireUpdate
            (stepAt K step) before out) τ ∧
        DescriptorPrefixes C (start + 5) τ ∧
        τ.vars "sorter.step" = step.val ∧
        τ.vars "source.gate.i" = start + 5 ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (6 + 6 + 22 +
        ((46 + 4 + 4 + 4) * 5 + 6) + 6) := by
  dsimp
  let C := parallelSorterRawCircuit hOld
    base labelWire
  let before := wireStateAt
    (paperBitonicSteps K) 0
    (parallelSorterBefore labelWire coordinate)
    (parallelSorterOutputWire hOld coordinate)
    step.val
  let out := parallelSorterOutputWire (K := K)
    hOld coordinate step.val
  let start := sorterGateBase oldGates N K
    coordinate.val step.val
  let coordinateBase :=
    oldWires +
      5 * paperSorterSteps K * coordinate.val
  have hout : ∀ s : Fin 5,
      (out s).val =
        freshBase coordinateBase step.val +
          s.val := by
    intro s
    rw [show out s =
      parallelSorterFreshWire coordinate
        step s from
      parallelSorterOutputWire_at
        hOld coordinate step s]
    rw [parallelSorterFreshWire_numeric]
    simp [freshWireBase, freshBase,
      coordinateBase]
    ring
  have hbaseB :
      freshBase coordinateBase step.val +
        4 < B := by
    have h := (out 4).isLt.trans hWires
    rw [hout 4] at h
    exact h
  have haddress4 :
      start + 4 <
        oldGates +
          (N * paperSorterSteps K) * 5 := by
    let address := parallelSorterGateCode
      oldGates N K
        (.inr ((coordinate, step),
          (4 : Fin 5)))
    have hval : address.val = start + 4 := by
      exact parallelSorterGateCode_numeric
        coordinate step 4
    rw [← hval]
    exact address.isLt
  have hstart :
      start + 5 ≤
        oldGates +
          (N * paperSorterSteps K) * 5 := by
    omega
  have hgate : ∀ s : Fin 5,
      C.gate
        (⟨start + s.val,
          by omega⟩ : Fin
          (oldGates +
            (N * paperSorterSteps K) * 5)) =
      pureComparatorGate
        (before (stepAt K step).low)
        (before (stepAt K step).high)
        out s := by
    intro s
    have haddr :
        (⟨start + s.val,
          by omega⟩ : Fin
          (oldGates +
            (N * paperSorterSteps K) * 5)) =
        parallelSorterGateCode
          oldGates N K
          (.inr ((coordinate, step), s)) := by
      apply Fin.ext
      exact (parallelSorterGateCode_numeric
        coordinate step s).symm
    rw [haddr]
    exact parallelSorter_gate_at_step
      hOld base labelWire coordinate
      step s
  exact emitSorterComparatorStep_spec
    C before step out coordinateBase
    hB hK hsteps hWires hGates
    hstart hbaseB hout hgate

end StrongSpernerSorterPhysicalStep
end FairDivision.FE.Hardness
