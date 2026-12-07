import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterStepLoadRAM
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterFreshWiresRAM
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterComparatorRowRAM
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterWireMapStoreRAM
import Mathlib.Tactic

/-!
# One full physical sorter comparator transition

This fixed command reads the next checked bitonic comparator, reads the
two current wires, computes five fresh addresses, emits the five
Pure-Circuit gate descriptors, and updates both wire-map entries.
Its gate-array identity premise is later discharged by the semantic
bitonic constructor at the selected address.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerSorterComparatorStepRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerSorterScheduleWords
open StrongSpernerSorterStepLoadRAM
open StrongSpernerSorterFreshWiresRAM
open StrongSpernerSorterComparatorRowRAM
open StrongSpernerSorterWireMapStoreRAM
open StrongSpernerDescriptorCellStoreRAM

def emitSorterComparatorStep : Com :=
  .seq loadSorterStep
    (.seq loadSorterCurrentWires
      (.seq prepareSorterFreshWires
        (.seq emitSorterComparatorRow
          storeSorterWireMap)))

/-- A single comparator transition has a uniform constant RAM cost.
The six-column descriptor bank advances by five exact gates and the
symbolic current-wire array takes the two expected replacements. -/
theorem emitSorterComparatorStep_spec
    {K wires G B start : ℕ}
    (C : PureCircuit wires G)
    (before : Fin K → Fin wires)
    (step : Fin (paperSorterSteps K))
    (out : Fin 5 → Fin wires)
    (coordinateBase : ℕ)
    (hB : 5 < B)
    (hK : K < B)
    (hstepsB : paperSorterSteps K < B)
    (hwiresB : wires < B)
    (hGB : G < B)
    (hstart : start + 5 ≤ G)
    (hbaseB : freshBase coordinateBase step.val + 4 < B)
    (hout : ∀ s : Fin 5,
      (out s).val =
        freshBase coordinateBase step.val + s.val)
    (hgate : ∀ s : Fin 5,
      C.gate
        (⟨start + s.val,
          by omega⟩ : Fin G) =
        pureComparatorGate
          (before (stepAt K step).low)
          (before (stepAt K step).high)
          out s) :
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
  intro σ ⟨hScheduleσ, hMapσ,
    hStepσ, hCoordσ,
    hSlotLimitσ, hZeroσ,
    hCursorσ, hPrefixσ⟩
  let g := stepAt K step
  obtain ⟨υ, rSchedule,
    hLowυ, hHighυ, hStepυ,
    hScheduleυ, hinυ, houtυ⟩ :=
    (loadSorterStep_spec K B step
      hK hstepsB) σ
      ⟨hScheduleσ, hStepσ⟩
  have hMapυ : WireMapArray before υ := by
    change υ.arrs "sorter.wireMap" =
      wireWords before
    rw [rSchedule.frame_arr
      "sorter.wireMap" (by decide)]
    exact hMapσ
  obtain ⟨θ, rWires, hLeftθ,
    hRightθ, hLowθ, hHighθ,
    hMapθ, hinθ, houtθ⟩ :=
    (loadSorterCurrentWires_spec
      before g hK hwiresB)
      υ ⟨hMapυ, hLowυ, hHighυ⟩
  have hStepθ : θ.vars "sorter.step" =
      step.val := by
    rw [rWires.frame_var
      "sorter.step" (by decide)]
    exact hStepυ
  have hCoordθ :
      θ.vars "sorter.coordinateBase" =
        coordinateBase := by
    rw [rWires.frame_var
      "sorter.coordinateBase" (by decide)]
    rw [rSchedule.frame_var
      "sorter.coordinateBase" (by decide)]
    exact hCoordσ
  obtain ⟨ζ, rFresh, hf0ζ,
    hf1ζ, hf2ζ, hf3ζ,
    hf4ζ, hArrζ, hinζ,
    houtζ⟩ :=
    (prepareSorterFreshWires_spec
      coordinateBase step.val B hB hbaseB)
      θ ⟨hCoordθ, hStepθ⟩
  have hLeftζ : ζ.vars "sorter.left" =
      (before g.low).val := by
    rw [rFresh.frame_var
      "sorter.left" (by decide)]
    exact hLeftθ
  have hRightζ : ζ.vars "sorter.right" =
      (before g.high).val := by
    rw [rFresh.frame_var
      "sorter.right" (by decide)]
    exact hRightθ
  have hSlotLimitζ :
      ζ.vars "sorter.slot.limit" = 5 := by
    rw [rFresh.frame_var
      "sorter.slot.limit" (by decide)]
    rw [rWires.frame_var
      "sorter.slot.limit" (by decide)]
    rw [rSchedule.frame_var
      "sorter.slot.limit" (by decide)]
    exact hSlotLimitσ
  have hZeroζ : ζ.vars "sorter.zero" = 0 := by
    rw [rFresh.frame_var
      "sorter.zero" (by decide)]
    rw [rWires.frame_var
      "sorter.zero" (by decide)]
    rw [rSchedule.frame_var
      "sorter.zero" (by decide)]
    exact hZeroσ
  have hCursorζ :
      ζ.vars "source.gate.i" = start := by
    rw [rFresh.frame_var
      "source.gate.i" (by decide)]
    rw [rWires.frame_var
      "source.gate.i" (by decide)]
    rw [rSchedule.frame_var
      "source.gate.i" (by decide)]
    exact hCursorσ
  have hPrefixζ : DescriptorPrefixes C start ζ := by
    intro f
    have harr : ζ.arrs f.arrayName =
        σ.arrs f.arrayName := by
      rw [rFresh.frame_arr
        f.arrayName (by cases f <;> decide)]
      rw [rWires.frame_arr
        f.arrayName (by cases f <;> decide)]
      exact rSchedule.frame_arr
        f.arrayName (by cases f <;> decide)
    simpa [harr] using hPrefixσ f
  have hStaticζ : StaticPrepared
      (before g.low).val
      (before g.high).val
      (freshBase coordinateBase step.val)
      ζ :=
    ⟨hLeftζ, hRightζ,
      hf0ζ, hf1ζ, hf2ζ,
      hf3ζ, hf4ζ, hZeroζ⟩
  obtain ⟨η, rRow, hPrefixη,
    hCursorη, _, _,
    hinη, houtη⟩ :=
    (emitSorterComparatorRow_spec
      C (before g.low)
      (before g.high) out
      (freshBase coordinateBase step.val)
      hB hwiresB hGB hstart
      hout hgate)
      ζ ⟨hSlotLimitζ,
        hCursorζ, hPrefixζ,
        hStaticζ⟩
  have hMapη : WireMapArray before η := by
    change η.arrs "sorter.wireMap" =
      wireWords before
    rw [rRow.frame_arr
      "sorter.wireMap" (by decide)]
    simpa [WireMapArray, hArrζ] using hMapθ
  have hLowη : η.vars "sorter.low" =
      g.low.val := by
    rw [rRow.frame_var
      "sorter.low" (by decide)]
    rw [rFresh.frame_var
      "sorter.low" (by decide)]
    exact hLowθ
  have hHighη : η.vars "sorter.high" =
      g.high.val := by
    rw [rRow.frame_var
      "sorter.high" (by decide)]
    rw [rFresh.frame_var
      "sorter.high" (by decide)]
    exact hHighθ
  have hf2η : η.vars "sorter.fresh2" =
      (out 2).val := by
    rw [rRow.frame_var
      "sorter.fresh2" (by decide)]
    rw [hout 2]
    exact hf2ζ
  have hf4η : η.vars "sorter.fresh4" =
      (out 4).val := by
    rw [rRow.frame_var
      "sorter.fresh4" (by decide)]
    rw [hout 4]
    exact hf4ζ
  obtain ⟨τ, rMap, hMapτ,
    hinτ, houtτ⟩ :=
    (storeSorterWireMap_spec
      before g out hK hwiresB)
      η ⟨hMapη, hLowη,
        hHighη, hf2η, hf4η⟩
  have hPrefixτ : DescriptorPrefixes C
      (start + 5) τ := by
    intro f
    have harr : τ.arrs f.arrayName =
        η.arrs f.arrayName :=
      rMap.frame_arr f.arrayName
        (by cases f <;> decide)
    simpa [harr] using hPrefixη f
  have hScheduleτ : ScheduleArrays K τ := by
    constructor
    · have r :=
        (rSchedule.seq (rWires.seq
          (rFresh.seq (rRow.seq rMap))))
      rw [r.frame_arr
        "sorter.schedule.low" (by decide)]
      exact hScheduleσ.1
    · have r :=
        (rSchedule.seq (rWires.seq
          (rFresh.seq (rRow.seq rMap))))
      rw [r.frame_arr
        "sorter.schedule.high" (by decide)]
      exact hScheduleσ.2
  have hStepτ : τ.vars "sorter.step" =
      step.val := by
    have r :=
      (rSchedule.seq (rWires.seq
        (rFresh.seq (rRow.seq rMap))))
    rw [r.frame_var
      "sorter.step" (by decide)]
    exact hStepσ
  have hCursorτ :
      τ.vars "source.gate.i" =
        start + 5 := by
    rw [rMap.frame_var
      "source.gate.i" (by decide)]
    exact hCursorη
  exact ⟨τ,
    by simpa [emitSorterComparatorStep]
      using rSchedule.seq
        (rWires.seq (rFresh.seq
          (rRow.seq rMap))),
    hScheduleτ, hMapτ,
    hPrefixτ, hStepτ,
    hCursorτ,
    by simpa [hinτ, hinη,
      hinζ, hinθ] using hinυ,
    by simpa [houtτ, houtη,
      houtζ, houtθ] using houtυ⟩

end StrongSpernerSorterComparatorStepRAM
end FairDivision.FE.Hardness
