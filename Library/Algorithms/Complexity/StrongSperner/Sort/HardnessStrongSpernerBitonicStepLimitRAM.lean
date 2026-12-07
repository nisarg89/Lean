import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicScheduleFullRAM
import Mathlib.Tactic

/-!
# Physical checked sorter schedule and step-limit register

The completed schedule generator leaves its accepted-pair count in
`schedule.out`. A final fixed register copy supplies the exact loop
limit expected by the physical sorter descriptor writer.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBitonicStepLimitRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerBitonicStackRAM
open StrongSpernerBitonicScheduleFullRAM
open StrongSpernerSorterScheduleWords
open StrongSpernerSorterStepLoadRAM
open StrongSpernerBitonicTaskFuel

def produceScheduleAndStepLimit : Com :=
  .seq generateBitonicSchedule
    (.assign "sorter.step.limit"
      (.var "schedule.out"))

theorem produceScheduleAndStepLimit_run
    (B K : ℕ) (σ : Env)
    (hK : σ.vars "sorter.copy.limit" = K)
    (hB : 3 < B)
    (hKB : K < B)
    (hLevelB : Nat.clog 2 K < B)
    (hPowerB : 2 ^ Nat.clog 2 K < B)
    (hCapacityB : sortNodes (Nat.clog 2 K) < B)
    (hOutputB : (lowWords K).length + 1 < B)
    (hStackTagLength :
      (σ.arrs "schedule.stack.tag").length =
        sortNodes (Nat.clog 2 K))
    (hStackLevelLength :
      (σ.arrs "schedule.stack.level").length =
        sortNodes (Nat.clog 2 K))
    (hStackOffsetLength :
      (σ.arrs "schedule.stack.offset").length =
        sortNodes (Nat.clog 2 K))
    (hLowLength :
      (σ.arrs "sorter.schedule.low").length =
        (lowWords K).length)
    (hHighLength :
      (σ.arrs "sorter.schedule.high").length =
        (highWords K).length) :
    ∃ τ, Run B produceScheduleAndStepLimit σ τ
        ((12 * Nat.clog 2 K + 25) +
          ((44 * 2 ^ Nat.clog 2 K + 132) *
            sortNodes (Nat.clog 2 K) + 4) + 2) ∧
      ScheduleArrays K τ ∧
      τ.vars "sorter.copy.limit" = K ∧
      τ.vars "sorter.step.limit" =
        paperSorterSteps K := by
  obtain ⟨υ, rSchedule,
    hScheduleυ, hOutυ⟩ :=
    generateBitonicSchedule_run B K σ
      hK hB hKB hLevelB hPowerB
      hCapacityB hOutputB
      hStackTagLength hStackLevelLength
      hStackOffsetLength hLowLength
      hHighLength
  have hOutB :
      υ.vars "schedule.out" < B := by
    rw [hOutυ]
    omega
  have eOut :
      (Expr.var "schedule.out").evalB B υ =
        some (υ.vars "schedule.out") :=
    evalB_var hOutB
  let τ := υ.setVar "sorter.step.limit"
    (υ.vars "schedule.out")
  have rLimit : Run B
      (.assign "sorter.step.limit"
        (.var "schedule.out"))
      υ τ 2 := by
    simpa [τ, Expr.size] using
      (Run.assign eOut)
  refine ⟨τ, ?_, ?_, ?_, ?_⟩
  · simpa [produceScheduleAndStepLimit,
      StrongSpernerBitonicScheduleFullRAM.outerCost,
      Nat.add_assoc] using
      rSchedule.seq rLimit
  · simpa [τ, ScheduleArrays] using
      hScheduleυ
  · have hCopyυ :
        υ.vars "sorter.copy.limit" = K := by
      rw [rSchedule.frame_var
        "sorter.copy.limit" (by decide)]
      exact hK
    simpa [τ] using hCopyυ
  · simpa [τ, hOutυ,
      (scheduleLengths K).1]

/-- The full physical scheduler, including the final step-limit copy,
has cubic RAM cost. -/
theorem produceScheduleAndStepLimit_cost_poly
    (K : ℕ) :
    ((12 * Nat.clog 2 K + 25) +
      ((44 * 2 ^ Nat.clog 2 K + 132) *
        sortNodes (Nat.clog 2 K) + 4) + 2) ≤
      2000 * (K + 1) ^ 3 + 2 := by
  have h := generateBitonicSchedule_cost_poly K
  simpa [StrongSpernerBitonicScheduleFullRAM.outerCost,
    Nat.add_assoc] using Nat.add_le_add_right h 2

end StrongSpernerBitonicStepLimitRAM
end FairDivision.FE.Hardness
