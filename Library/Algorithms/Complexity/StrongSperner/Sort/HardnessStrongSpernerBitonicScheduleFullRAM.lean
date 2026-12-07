import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicOuterStepRAM
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicScheduleSetupRAM
import Mathlib.Tactic

/-!
# Complete fixed physical bitonic schedule generator

The proof-only variant is read from the active RAM stack columns. No
ranking counter is added to the machine. Each physical pop reduces
this variant by one, while the checked output-column invariant is
preserved.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBitonicScheduleFullRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerBitonicTaskExpansion
open StrongSpernerBitonicTaskFuel
open StrongSpernerBitonicStackState
open StrongSpernerBitonicStackUnique
open StrongSpernerBitonicScheduleInvariant
open StrongSpernerBitonicScheduleSetupRAM
open StrongSpernerBitonicOuterStepRAM
open StrongSpernerBitonicStackRAM
open StrongSpernerSorterScheduleWords
open StrongSpernerSorterStepLoadRAM

/-- A mathematical termination ranking extracted from the three
active stack columns. It does not occur in the physical RAM command. -/
noncomputable def stackPotential
    (capacity : ℕ) (σ : Env) : ℕ := by
  classical
  exact if h : ∃ pending : List Task, StackArrays pending capacity σ then
    taskListNodes (Classical.choose h)
  else 0

theorem stackPotential_eq
    (capacity : ℕ) (σ : Env)
    (pending : List Task)
    (hStack : StackArrays pending capacity σ) :
    stackPotential capacity σ =
      taskListNodes pending := by
  classical
  have h : ∃ available : List Task, StackArrays available capacity σ :=
    ⟨pending, hStack⟩
  rw [stackPotential, dite_eq_left h]
  exact congrArg taskListNodes
    (stackArrays_unique capacity σ (Classical.choose h)
      pending (Classical.choose_spec h) hStack)

private def outerCondition : Cond :=
  .lt (.lit 0) (.var "schedule.sp")

private def outerBody : Com :=
  .seq popTask processTask

def outerCost (K : ℕ) : ℕ :=
  44 * 2 ^ Nat.clog 2 K + 128

/-- The fixed while loop starts from any state satisfying the global
schedule invariant. Its cost depends on the initial active task-node
count and is bounded by the polynomial stack capacity. -/
theorem schedule_outer_loop_run
    (B K : ℕ) (σ : Env)
    (hB : 3 < B)
    (hKB : K < B)
    (hPowerB : 2 ^ Nat.clog 2 K < B)
    (hCapacityB : sortNodes (Nat.clog 2 K) < B)
    (hOutputB : (lowWords K).length + 1 < B)
    (hI : ScheduleInvariant K σ) :
    ∃ τ, Run B
        (.while outerCondition outerBody)
        σ τ
        ((outerCost K + 4) *
          sortNodes (Nat.clog 2 K) + 4) ∧
      ScheduleArrays K τ ∧
      τ.vars "schedule.out" = (lowWords K).length := by
  let capacity := sortNodes (Nat.clog 2 K)
  let I : Env → Prop := ScheduleInvariant K
  let V : Env → ℕ := stackPotential capacity
  let P := outerCost K
  have hdef : ∀ ρ, I ρ →
      ∃ value, outerCondition.evalB B ρ =
        some value := by
    intro ρ hIρ
    rcases hIρ with
      ⟨completed, pending, hStack,
        hNodes, hWithin, hPartition,
        hK, hPower, hOut,
        hLowPrefix, hHighPrefix⟩
    have hSpB : ρ.vars "schedule.sp" < B := by
      have hlen := taskList_length_le_nodes
        pending
      have hSp := hStack.1
      omega
    have eZero :
        (Expr.lit 0).evalB B ρ = some 0 :=
      evalB_lit (by omega)
    have eSp :
        (Expr.var "schedule.sp").evalB B ρ =
          some (ρ.vars "schedule.sp") :=
      evalB_var hSpB
    exact ⟨decide (0 < ρ.vars "schedule.sp"),
      by simpa [outerCondition] using
        evalB_condLt eZero eSp⟩
  have hstep : ∀ ρ, I ρ →
      outerCondition.evalB B ρ = some true →
      ∃ θ, Run B outerBody ρ θ P ∧
        I θ ∧ V θ < V ρ := by
    intro ρ hIρ htrue
    rcases hIρ with
      ⟨completed, pending, hStack,
        hNodes, hWithin, hPartition,
        hK, hPower, hOut,
        hLowPrefix, hHighPrefix⟩
    have hSpB : ρ.vars "schedule.sp" < B := by
      have hlen := taskList_length_le_nodes
        pending
      have hSp := hStack.1
      omega
    have eZero :
        (Expr.lit 0).evalB B ρ = some 0 :=
      evalB_lit (by omega)
    have eSp :
        (Expr.var "schedule.sp").evalB B ρ =
          some (ρ.vars "schedule.sp") :=
      evalB_var hSpB
    have heval : outerCondition.evalB B ρ =
        some (decide
          (0 < ρ.vars "schedule.sp")) := by
      simpa [outerCondition] using
        evalB_condLt eZero eSp
    have hpositive : 0 < ρ.vars "schedule.sp" := by
      by_contra hn
      have hz : ρ.vars "schedule.sp" = 0 := by
        omega
      rw [hz] at heval
      simp at heval
      rw [htrue] at heval
      cases heval
    have hPendingNonempty : pending ≠ [] := by
      intro heq
      subst pending
      have hSp := hStack.1
      simp at hSp
      omega
    have hIWhole : ScheduleInvariant K ρ :=
      ⟨completed, pending, hStack,
        hNodes, hWithin, hPartition,
        hK, hPower, hOut,
        hLowPrefix, hHighPrefix⟩
    obtain ⟨θ, rStep, hIθ,
      next, hStackθ, hDecrease⟩ :=
      outer_step_run B K pending ρ
        hB hKB hPowerB hCapacityB hOutputB
        hIWhole hStack hPendingNonempty
    refine ⟨θ, ?_, hIθ, ?_⟩
    · exact rStep
    · have hVρ : V ρ =
          taskListNodes pending :=
        stackPotential_eq capacity ρ
          pending hStack
      have hVθ : V θ =
          taskListNodes next :=
        stackPotential_eq capacity θ
          next hStackθ
      simpa [hVρ, hVθ] using hDecrease
  obtain ⟨τ, rLoop, hIτ,
    hfalse⟩ :=
    Run.while_count I V P hdef hstep hI
  rcases hI with
    ⟨completed₀, pending₀, hStack₀,
      hNodes₀, hWithin₀, hPartition₀,
      hK₀, hPower₀, hOut₀,
      hLow₀, hHigh₀⟩
  have hInitialV : V σ ≤ capacity := by
    change stackPotential capacity σ ≤ capacity
    rw [stackPotential_eq capacity σ
      pending₀ hStack₀]
    exact hNodes₀
  rcases hIτ with
    ⟨completed, pending, hStack,
      hNodes, hWithin, hPartition,
      hK, hPower, hOut,
      hLowPrefix, hHighPrefix⟩
  have hSpB : τ.vars "schedule.sp" < B := by
    have hlen := taskList_length_le_nodes
      pending
    have hSp := hStack.1
    omega
  have eZero :
      (Expr.lit 0).evalB B τ = some 0 :=
    evalB_lit (by omega)
  have eSp :
      (Expr.var "schedule.sp").evalB B τ =
        some (τ.vars "schedule.sp") :=
    evalB_var hSpB
  have heval : outerCondition.evalB B τ =
      some (decide
        (0 < τ.vars "schedule.sp")) := by
    simpa [outerCondition] using
      evalB_condLt eZero eSp
  have hEmpty : τ.vars "schedule.sp" = 0 := by
    by_contra hn
    have hp : 0 < τ.vars "schedule.sp" := by
      omega
    simp [hp] at heval
    rw [hfalse] at heval
    cases heval
  have hIWhole : ScheduleInvariant K τ :=
    ⟨completed, pending, hStack,
      hNodes, hWithin, hPartition,
      hK, hPower, hOut,
      hLowPrefix, hHighPrefix⟩
  have hSchedule : ScheduleArrays K τ :=
    schedule_invariant_finish K τ
      hIWhole hEmpty
  have hCursor :=
    schedule_invariant_finish_cursor K τ
      hIWhole hEmpty
  refine ⟨τ, ?_, hSchedule, hCursor⟩
  have hCost :
      ((1 + outerCondition.size + P) * V σ +
          1 + outerCondition.size) ≤
        ((outerCost K + 4) * capacity + 4) := by
    have hCoefficient : 1 + outerCondition.size + P = outerCost K + 4 := by
      change 4 + outerCost K = outerCost K + 4
      omega
    rw [hCoefficient]
    change (outerCost K + 4) * V σ + 4 ≤ (outerCost K + 4) * capacity + 4
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hInitialV) 4
  exact rLoop.mono hCost

/-- Full fixed RAM command, from initialized schedule arrays to the
exact two checked comparator columns. -/
theorem generateBitonicSchedule_run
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
    ∃ τ, Run B generateBitonicSchedule σ τ
        ((12 * Nat.clog 2 K + 25) +
          ((outerCost K + 4) *
            sortNodes (Nat.clog 2 K) + 4)) ∧
      ScheduleArrays K τ ∧
      τ.vars "schedule.out" = (lowWords K).length := by
  obtain ⟨υ, rSetup, hIυ⟩ :=
    scheduleSetup_run B K σ hK hB hKB
      hLevelB hPowerB hCapacityB
      hStackTagLength hStackLevelLength
      hStackOffsetLength hLowLength
      hHighLength
  obtain ⟨τ, rLoop, hScheduleτ, hCursorτ⟩ :=
    schedule_outer_loop_run B K υ
      hB hKB hPowerB hCapacityB
      hOutputB hIυ
  refine ⟨τ, ?_, hScheduleτ, hCursorτ⟩
  simpa [generateBitonicSchedule,
    outerCondition, outerBody]
    using rSetup.seq rLoop

/-- A cubic bound in the public sorter copy count for the complete
physical schedule command. The numerical constant is deliberately
loose; it absorbs every stack dispatch, candidate comparison, and
loop-condition evaluation. -/
theorem generateBitonicSchedule_cost_poly
    (K : ℕ) :
    ((12 * Nat.clog 2 K + 25) +
      ((outerCost K + 4) *
        sortNodes (Nat.clog 2 K) + 4)) ≤
      2000 * (K + 1) ^ 3 := by
  let n := K + 1
  have hn : 1 ≤ n := by
    dsimp [n]
    omega
  have htwo : 2 * K ≤ 2 ^ K :=
    Nat.mul_le_pow (by decide) K
  have hk : Nat.clog 2 K ≤ n := by
    have h := Nat.clog_le_of_le_pow
      (show K ≤ 2 ^ K by omega)
    dsimp [n]
    omega
  have hp : 2 ^ Nat.clog 2 K ≤ 2 * n := by
    simpa [n] using power_clog_le_double K
  have hc : sortNodes (Nat.clog 2 K) ≤
      6 * n ^ 2 + 2 := by
    simpa [n] using sortNodes_clog_poly K
  have hleft :
      outerCost K + 4 ≤ 88 * n + 132 := by
    dsimp [outerCost]
    omega
  have hmul :
      (outerCost K + 4) *
          sortNodes (Nat.clog 2 K) ≤
        (88 * n + 132) *
          (6 * n ^ 2 + 2) :=
    Nat.mul_le_mul hleft hc
  have hn2 : n ^ 2 ≤ n ^ 3 := by
    calc
      n ^ 2 = n ^ 2 * 1 := by omega
      _ ≤ n ^ 2 * n :=
        Nat.mul_le_mul_left _ hn
      _ = n ^ 3 := by ring
  have hn1 : n ≤ n ^ 3 := by
    have hsq : n ≤ n ^ 2 := by
      calc
        n = n * 1 := by omega
        _ ≤ n * n := Nat.mul_le_mul_left _ hn
        _ = n ^ 2 := by ring
    omega
  have hunit : 1 ≤ n ^ 3 := by
    omega
  change 12 * Nat.clog 2 K + 25 +
    ((outerCost K + 4) * sortNodes (Nat.clog 2 K) + 4) ≤ 2000 * n ^ 3
  calc
    _ ≤ 12 * n + 29 + (88 * n + 132) * (6 * n ^ 2 + 2) := by omega
    _ ≤ 2000 * n ^ 3 := by nlinarith only [hn2, hn1, hunit]

end StrongSpernerBitonicScheduleFullRAM
end FairDivision.FE.Hardness
