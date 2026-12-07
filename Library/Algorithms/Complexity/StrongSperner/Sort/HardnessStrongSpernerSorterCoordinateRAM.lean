import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterPhysicalStep
import Mathlib.Tactic

/-!
# All bitonic comparator blocks for one StrongSperner coordinate

A fixed counted loop traverses the checked comparator schedule.  At
each step it invokes the physical five-gate producer and updates the
live wire-map array.  The final array is the exact symbolic sorted
wire map of the semantic sorter constructor.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerSorterCoordinateRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerSorterScheduleWords
open StrongSpernerSorterNetworkState
open StrongSpernerSorterNumericAddresses
open StrongSpernerSorterFreshWiresRAM
open StrongSpernerSorterStepLoadRAM
open StrongSpernerSorterComparatorStepRAM
open StrongSpernerSorterPhysicalStep
open StrongSpernerDescriptorCellStoreRAM

def sorterCoordinateBody : Com :=
  .seq emitSorterComparatorStep
    (.assign "sorter.step"
      (.add (.var "sorter.step") (.lit 1)))

def emitSorterCoordinate : Com :=
  .seq (.assign "sorter.step" (.lit 0))
    (.while (.lt (.var "sorter.step") (.var "sorter.step.limit")) sorterCoordinateBody)

private def Invariant
    {oldWires oldGates N K : ℕ}
    (hOld : 0 < oldWires)
    (base : PureCircuit oldWires oldGates)
    (labelWire : Fin N → Fin K →
      Fin oldWires)
    (coordinate : Fin N)
    (initialIn initialOut : List ℕ)
    (ρ : Env) : Prop :=
  let C := parallelSorterRawCircuit hOld
    base labelWire
  let before := parallelSorterBefore
    labelWire coordinate
  let out := parallelSorterOutputWire (K := K)
    hOld coordinate
  let current := wireStateAt
    (paperBitonicSteps K) 0 before out
      (ρ.vars "sorter.step")
  let cursor := sorterGateBase oldGates N K
    coordinate.val (ρ.vars "sorter.step")
  ρ.vars "sorter.step" ≤ paperSorterSteps K ∧
    ρ.vars "sorter.step.limit" =
      paperSorterSteps K ∧
    ρ.vars "sorter.coordinateBase" =
      oldWires +
        5 * paperSorterSteps K * coordinate.val ∧
    ρ.vars "sorter.slot.limit" = 5 ∧
    ρ.vars "sorter.zero" = 0 ∧
    ρ.vars "source.gate.i" = cursor ∧
    ScheduleArrays K ρ ∧
    WireMapArray current ρ ∧
    DescriptorPrefixes C cursor ρ ∧
    ρ.inp = initialIn ∧ ρ.out = initialOut

/-- The physical sorter emits all comparator blocks for a coordinate.
The only initial array assumption is the current coordinate's input
wire-map; the step loop overwrites it to the exact final map. -/
theorem emitSorterCoordinate_spec
    {oldWires oldGates N K B : ℕ}
    (hOld : 0 < oldWires)
    (base : PureCircuit oldWires oldGates)
    (labelWire : Fin N → Fin K →
      Fin oldWires)
    (coordinate : Fin N)
    (hB : 5 < B)
    (hK : K < B)
    (hsteps : paperSorterSteps K < B)
    (hWires :
      oldWires +
        (N * paperSorterSteps K) * 5 < B)
    (hGates :
      oldGates +
        (N * paperSorterSteps K) * 5 < B) :
    let C := parallelSorterRawCircuit hOld
      base labelWire
    let before := parallelSorterBefore
      labelWire coordinate
    let out := parallelSorterOutputWire (K := K)
      hOld coordinate
    let start := sorterGateBase oldGates N K
      coordinate.val 0
    let finish := sorterGateBase oldGates N K
      coordinate.val (paperSorterSteps K)
    Spec B
      (fun σ =>
        σ.vars "sorter.step.limit" =
          paperSorterSteps K ∧
        σ.vars "sorter.coordinateBase" =
          oldWires +
            5 * paperSorterSteps K *
              coordinate.val ∧
        σ.vars "sorter.slot.limit" = 5 ∧
        σ.vars "sorter.zero" = 0 ∧
        σ.vars "source.gate.i" = start ∧
        ScheduleArrays K σ ∧
        WireMapArray before σ ∧
        DescriptorPrefixes C start σ)
      emitSorterCoordinate
      (fun σ τ =>
        ScheduleArrays K τ ∧
        WireMapArray
          (comparatorNetworkConstruction
            (paperBitonicSteps K) 0
            before out).2 τ ∧
        DescriptorPrefixes C finish τ ∧
        τ.vars "source.gate.i" = finish ∧
        τ.vars "sorter.step" =
          paperSorterSteps K ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((6 + 6 + 22 +
        ((46 + 4 + 4 + 4) * 5 + 6) + 6 + 4 + 4) *
        paperSorterSteps K + 6) := by
  dsimp
  intro σ ⟨hLimitσ, hCoordBaseσ,
    hSlotLimitσ, hZeroσ,
    hCursorσ, hScheduleσ,
    hMapσ, hPrefixσ⟩
  let C := parallelSorterRawCircuit hOld
    base labelWire
  let before := parallelSorterBefore
    labelWire coordinate
  let out := parallelSorterOutputWire (K := K)
    hOld coordinate
  let I := Invariant hOld base labelWire
    coordinate σ.inp σ.out
  let stepCost := 6 + 6 + 22 +
    ((46 + 4 + 4 + 4) * 5 + 6) + 6
  have hstep : Spec B
      (fun ρ => I ρ ∧
        ρ.vars "sorter.step" <
          paperSorterSteps K)
      sorterCoordinateBody
      (fun ρ θ => I θ ∧
        θ.vars "sorter.step" =
          ρ.vars "sorter.step" + 1)
      (stepCost + 4) := by
    intro ρ ⟨⟨hle, hlimitρ,
      hcoordρ, hslotρ, hzeroρ,
      hcursorρ, hscheduleρ,
      hmapρ, hprefixρ,
      hinρ, houtρ⟩, hlt⟩
    let k := ρ.vars "sorter.step"
    let step : Fin (paperSorterSteps K) :=
      ⟨k, hlt⟩
    obtain ⟨υ, rStep, hscheduleυ,
      hmapυ, hprefixυ,
      hstepυ, hcursorυ,
      hinυ, houtυ⟩ :=
      (emitParallelSorterStep_spec
        hOld base labelWire coordinate
        step hB hK hsteps
        hWires hGates)
        ρ ⟨hscheduleρ, hmapρ,
          rfl, hcoordρ, hslotρ,
          hzeroρ, hcursorρ,
          hprefixρ⟩
    have hNextB : k + 1 < B := by
      omega
    have hStepIndex : υ.vars "sorter.step" = k := hstepυ
    have eIndex : (Expr.var "sorter.step").evalB B υ = some k := by
      rw [← hStepIndex]
      apply evalB_var
      rw [hStepIndex]
      exact step.isLt.trans hsteps
    have eNext :
        (Expr.add (.var "sorter.step")
          (.lit 1)).evalB B υ =
            some (k + 1) := by
      simpa only [Expr.add, Bop.apply_add] using
        (evalB_bin (op := .add) eIndex (evalB_lit (by omega : 1 < B))
          (by simpa only [Bop.apply_add] using hNextB))
    let θ := υ.setVar "sorter.step" (k + 1)
    have rIncrement : Run B
        (.assign "sorter.step"
          (.add (.var "sorter.step")
            (.lit 1))) υ θ 4 := by
      simpa [θ, Expr.size] using
        Run.assign eNext
    have rBody : Run B sorterCoordinateBody
        ρ θ (stepCost + 4) := by
      simpa [sorterCoordinateBody,
        stepCost] using
        rStep.seq rIncrement
    have hcursorNext :
        sorterGateBase oldGates N K
          coordinate.val (k + 1) =
        sorterGateBase oldGates N K
          coordinate.val k + 5 := by
      simp [sorterGateBase]
      ring
    have hmapNext :
        WireMapArray
          (wireStateAt
            (paperBitonicSteps K) 0
            before out (k + 1)) θ := by
      have hstate : wireStateAt (paperBitonicSteps K) 0 before out (k + 1) =
          comparatorWireUpdate (stepAt K step)
            (wireStateAt (paperBitonicSteps K) 0 before out k) (out k) := by
        let stepInList : Fin (paperBitonicSteps K).length :=
          ⟨k, by simpa only [paperSorterSteps] using hlt⟩
        have hUpdate : (paperBitonicSteps K).get stepInList = stepAt K step := by
          unfold stepAt
          exact congrArg (paperBitonicSteps K).get (Fin.ext rfl)
        have hTransition := wireStateAt_succ (paperBitonicSteps K) 0 before out stepInList
        rw [hUpdate] at hTransition
        simpa only [stepInList, Fin.val_mk, Nat.zero_add] using hTransition
      rw [hstate]
      simpa only [θ, WireMapArray, Env.setVar, before, out] using hmapυ
    have hprefixNext : DescriptorPrefixes C
        (sorterGateBase oldGates N K
          coordinate.val (k + 1)) θ := by
      simpa [θ, hcursorNext,
        DescriptorPrefixes]
        using hprefixυ
    have hIθ : I θ := by
      refine ⟨by simp [θ]; omega,
        ?_, ?_, ?_, ?_,
        ?_, ?_, hmapNext,
        hprefixNext, ?_, ?_⟩
      · rw [rBody.frame_var
          "sorter.step.limit" (by decide)]
        exact hlimitρ
      · rw [rBody.frame_var
          "sorter.coordinateBase"
            (by decide)]
        exact hcoordρ
      · rw [rBody.frame_var
          "sorter.slot.limit" (by decide)]
        exact hslotρ
      · rw [rBody.frame_var
          "sorter.zero" (by decide)]
        exact hzeroρ
      · simpa [θ, hcursorNext]
          using hcursorυ
      · simpa only [θ, ScheduleArrays, Env.setVar] using hscheduleυ
      · exact rBody.frame_inp
          (by decide) |>.trans hinρ
      · exact rBody.out_eq
          (by decide) |>.trans houtρ
    exact ⟨θ, rBody, hIθ,
      by simp [θ, k]⟩
  have hle : ∀ ρ, I ρ →
      ρ.vars "sorter.step" ≤
        paperSorterSteps K :=
    fun _ h => h.1
  have hcount : ∀ ρ, I ρ →
      ρ.vars "sorter.step.limit" =
        paperSorterSteps K :=
    fun _ h => h.2.1
  have hloop := Spec.forRangeZero
    "sorter.step" "sorter.step.limit"
    I (paperSorterSteps K)
    (stepCost + 4) hsteps
    hle hcount hstep
  have hpre : I
      (σ.setVar "sorter.step" 0) := by
    refine ⟨by simp [Env.setVar],
      ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_,
      by simp [Env.setVar],
      by simp [Env.setVar]⟩
    · simpa [Env.setVar] using hLimitσ
    · simpa [Env.setVar] using hCoordBaseσ
    · simpa [Env.setVar] using hSlotLimitσ
    · simpa [Env.setVar] using hZeroσ
    · simpa [Env.setVar, sorterGateBase]
        using hCursorσ
    · simpa [Env.setVar,
        ScheduleArrays] using hScheduleσ
    · simpa [Env.setVar,
        WireMapArray, wireStateAt_zero]
        using hMapσ
    · simpa [Env.setVar,
        DescriptorPrefixes,
        sorterGateBase] using hPrefixσ
  obtain ⟨τ, hr, hIτ, hstepτ⟩ :=
    hloop σ hpre
  rcases hIτ with
    ⟨_, _, _, _, _, hcursorτ,
      hscheduleτ, hmapτ,
      hprefixτ, hinτ, houtτ⟩
  have hfinal : wireStateAt
      (paperBitonicSteps K) 0
      before out
      (paperSorterSteps K) =
      (comparatorNetworkConstruction
        (paperBitonicSteps K) 0
        before out).2 := by
    simpa [paperSorterSteps] using
      wireStateAt_final
        (paperBitonicSteps K) 0
        before out
  have hMapFinal : WireMapArray
      (comparatorNetworkConstruction (paperBitonicSteps K) 0 before out).2 τ := by
    rw [← hfinal]
    change WireMapArray (wireStateAt (paperBitonicSteps K) 0 before out (τ.vars "sorter.step")) τ
      at hmapτ
    rw [hstepτ] at hmapτ
    exact hmapτ
  exact ⟨τ,
    by simpa [emitSorterCoordinate,
      stepCost] using hr,
    hscheduleτ,
    hMapFinal,
    by simpa [hstepτ] using hprefixτ,
    by simpa [hstepτ] using hcursorτ,
    hstepτ, hinτ, houtτ⟩

end StrongSpernerSorterCoordinateRAM
end FairDivision.FE.Hardness
