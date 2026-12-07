import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicLayerOuterRAM
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicSortOuterRAM
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicStackUnique
import Mathlib.Tactic

/-!
# Uniform physical outer step of the bitonic schedule generator

One fixed command pops any of the four task tags. The task-tree node
measure drops by one, and the schedule columns remain exactly aligned
with the checked bitonic network. The uniform cost covers the widest
possible layer, so the RAM while rule can be applied.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBitonicOuterStepRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerBitonicTaskExpansion
open StrongSpernerBitonicTaskFuel
open StrongSpernerBitonicTaskBounds
open StrongSpernerBitonicStackState
open StrongSpernerBitonicStackUnique
open StrongSpernerBitonicScheduleInvariant
open StrongSpernerBitonicSortOuterRAM
open StrongSpernerBitonicMergeOuterRAM
open StrongSpernerBitonicZeroOuterRAM
open StrongSpernerBitonicLayerOuterRAM
open StrongSpernerSorterScheduleWords

private def outerBody : Com :=
  .seq StrongSpernerBitonicStackRAM.popTask
    StrongSpernerBitonicStackRAM.processTask

theorem outer_step_run
    (B K : ℕ) (pending : List Task)
    (σ : Env)
    (hB : 3 < B)
    (hKB : K < B)
    (hPowerB : 2 ^ Nat.clog 2 K < B)
    (hCapacityB : sortNodes (Nat.clog 2 K) < B)
    (hOutputB : (lowWords K).length + 1 < B)
    (hI : ScheduleInvariant K σ)
    (hStack : StackArrays pending
      (sortNodes (Nat.clog 2 K)) σ)
    (hNonempty : pending ≠ []) :
    ∃ τ, Run B outerBody σ τ
        (44 * 2 ^ Nat.clog 2 K + 128) ∧
      ScheduleInvariant K τ ∧
      ∃ next : List Task,
        StackArrays next
          (sortNodes (Nat.clog 2 K)) τ ∧
        taskListNodes next <
          taskListNodes pending := by
  rcases hI with
    ⟨completed, pendingI, hStackI,
      hNodes, hWithin, hPartition,
      hK, hPower, hOut,
      hLowPrefix, hHighPrefix⟩
  have hPendingEq : pendingI = pending :=
    stackArrays_unique
      (sortNodes (Nat.clog 2 K)) σ
      pendingI pending hStackI hStack
  subst pendingI
  cases pending with
  | nil => exact False.elim (hNonempty rfl)
  | cons head tail =>
      cases head with
      | sort level offset =>
          cases level with
          | zero =>
              obtain ⟨τ, r, hIτ,
                hStackτ, hDec⟩ :=
                zeroSort_outer_step B K offset
                  completed tail σ hB hPowerB
                  hCapacityB hStackI hNodes
                  hWithin hPartition hK hPower
                  hOut hLowPrefix hHighPrefix
              exact ⟨τ,
                by simpa [outerBody] using
                  r.mono (by omega),
                hIτ, tail, hStackτ, hDec⟩
          | succ k =>
              obtain ⟨τ, r, hIτ,
                hStackτ, hDec⟩ :=
                positiveSort_outer_step B K k
                  offset completed tail σ
                  hB hPowerB hCapacityB
                  hStackI hNodes hWithin
                  hPartition hK hPower hOut
                  hLowPrefix hHighPrefix
              exact ⟨τ,
                by simpa [outerBody] using
                  r.mono (by omega),
                hIτ,
                expand (.sort (k + 1) offset) ++ tail,
                hStackτ, hDec⟩
      | merge level offset =>
          cases level with
          | zero =>
              obtain ⟨τ, r, hIτ,
                hStackτ, hDec⟩ :=
                zeroMerge_outer_step B K offset
                  completed tail σ hB hPowerB
                  hCapacityB hStackI hNodes
                  hWithin hPartition hK hPower
                  hOut hLowPrefix hHighPrefix
              exact ⟨τ,
                by simpa [outerBody] using
                  r.mono (by omega),
                hIτ, tail, hStackτ, hDec⟩
          | succ k =>
              obtain ⟨τ, r, hIτ,
                hStackτ, hDec⟩ :=
                positiveMerge_outer_step B K k
                  offset completed tail σ
                  hB hPowerB hCapacityB
                  hStackI hNodes hWithin
                  hPartition hK hPower hOut
                  hLowPrefix hHighPrefix
              exact ⟨τ,
                by simpa [outerBody] using
                  r.mono (by omega),
                hIτ,
                expand (.merge (k + 1) offset) ++ tail,
                hStackτ, hDec⟩
      | compare level offset =>
          have hLayerPower : 2 ^ level ≤
              2 ^ Nat.clog 2 K := by
            have hh :=
              hWithin (.compare level offset)
                (by simp)
            simp [TaskWithin, Nat.pow_succ] at hh
            omega
          obtain ⟨τ, r, hIτ,
            hStackτ, hDec⟩ :=
            compare_outer_step B K level offset
              completed tail σ hB hKB hPowerB
              hCapacityB hOutputB hStackI
              hNodes hWithin hPartition hK
              hPower hOut hLowPrefix hHighPrefix
          refine ⟨τ, ?_, hIτ, tail,
            hStackτ, hDec⟩
          simpa [outerBody] using
            r.mono (by omega)
      | cross level offset =>
          have hLayerPower : 2 ^ level ≤
              2 ^ Nat.clog 2 K := by
            have hh :=
              hWithin (.cross level offset)
                (by simp)
            simp [TaskWithin, Nat.pow_succ] at hh
            omega
          obtain ⟨τ, r, hIτ,
            hStackτ, hDec⟩ :=
            cross_outer_step B K level offset
              completed tail σ hB hKB hPowerB
              hCapacityB hOutputB hStackI
              hNodes hWithin hPartition hK
              hPower hOut hLowPrefix hHighPrefix
          refine ⟨τ, ?_, hIτ, tail,
            hStackτ, hDec⟩
          simpa [outerBody] using
            r.mono (by omega)

end StrongSpernerBitonicOuterStepRAM
end FairDivision.FE.Hardness
