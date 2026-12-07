import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGateScheduleSemantics
import Mathlib.Tactic

/-!
# Static size and address bounds for the fixed gate writer

At most seven positions are written for one gate; every position is a
valid cell of the dense `N × N` graph. The endpoint expressions are
constant-size syntax independent of the source dimensions. These
bounds feed the later gate-loop word-RAM proof.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitGateScheduleRAM

open Lax808846Proofs.Imp

/-- Every gate's row-major store address fits the dense graph array. -/
theorem numericGateIndex_lt_graphSquare
    {n m : ℕ} (g : Fin m) (gate : PureGate n)
    (p : ℕ) (hp : p ∈ thresholdGateNumericFormula g gate) :
    p < (n + m * 4) * (n + m * 4) := by
  rw [← thresholdGateNumericIndices_eq_formula] at hp
  unfold thresholdGateNumericIndices at hp
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp
  exact (finProdFinEquiv (thresholdEdgeAddress e)).isLt

/-- The arithmetic endpoint used by a physical auxiliary-slot write
fits in the declared graph dimension. -/
theorem aux_numeric_lt_graphSize
    {n m : ℕ} (g : Fin m) (slot : Fin 4) :
    n + slot.val + 4 * g.val < n + m * 4 := by
  have hg : g.val < m := g.isLt
  have hs : slot.val < 4 := slot.isLt
  omega

/-- Row-major arithmetic stays below the graph-square capacity. -/
theorem rowMajor_lt_graphSquare
    (N source target : ℕ)
    (hsource : source < N) (htarget : target < N) :
    target + N * source < N * N := by
  calc
    target + N * source < N + N * source :=
      Nat.add_lt_add_right htarget _
    _ = N * (source + 1) := by ring
    _ ≤ N * N :=
      Nat.mul_le_mul_left N (Nat.succ_le_of_lt hsource)

/-- All source-register expressions have constant syntax size. -/
theorem wire_size (name : String) :
    (wire name).size = 1 := rfl

/-- Auxiliary-register arithmetic has a fixed seven-node syntax tree. -/
theorem aux_size (slot : ℕ) :
    (aux slot).size = 7 := rfl

/-- Expression-size contribution of one endpoint pair. -/
def edgeWriteCost (e : Expr × Expr) : ℕ :=
  (1 + e.1.size) + (1 + e.2.size) + 13

/-- Static cost budget for one branch's sequence of edge writes,
including the final skip command. -/
def scheduleCost (schedule : List (Expr × Expr)) : ℕ :=
  schedule.foldr (fun e k => edgeWriteCost e + k) 1

private theorem scheduleCost_le
    (schedule : List (Expr × Expr))
    (hsize : ∀ e ∈ schedule,
      e.1.size ≤ 7 ∧ e.2.size ≤ 7) :
    scheduleCost schedule ≤ 29 * schedule.length + 1 := by
  induction schedule with
  | nil => simp [scheduleCost]
  | cons e tail ih =>
      have he := hsize e (by simp)
      have ht : ∀ x ∈ tail,
          x.1.size ≤ 7 ∧ x.2.size ≤ 7 := by
        intro x hx
        exact hsize x (by simp [hx])
      have htail := ih ht
      change edgeWriteCost e + scheduleCost tail ≤ 29 * (tail.length + 1) + 1
      unfold edgeWriteCost
      omega

private theorem branch_expression_sizes
    (schedule : List (Expr × Expr))
    (h : schedule = negSchedule ∨
      schedule = norSchedule ∨
      schedule = purifySchedule) :
    ∀ e ∈ schedule,
      e.1.size ≤ 7 ∧ e.2.size ≤ 7 := by
  rcases h with rfl | rfl | rfl <;>
    simp [negSchedule, norSchedule,
      purifySchedule, cycleSchedule,
      wire, aux, Expr.size]

/-- Every gate branch has at most 204 units of fixed schedule cost. -/
theorem gateSchedule_cost_le
    {n : ℕ} (gate : PureGate n) :
    scheduleCost (gateSchedule gate) ≤ 204 := by
  have hsize : ∀ e ∈ gateSchedule gate,
      e.1.size ≤ 7 ∧ e.2.size ≤ 7 := by
    apply branch_expression_sizes
    cases gate <;>
      simp [gateSchedule]
  have h := scheduleCost_le (gateSchedule gate) hsize
  have hlen := gateSchedule_length_le_seven gate
  omega

end CircuitGateScheduleRAM
end FairDivision.FE.Hardness
