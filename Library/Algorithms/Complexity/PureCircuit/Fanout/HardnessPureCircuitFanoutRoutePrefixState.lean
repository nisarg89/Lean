import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutStreamingRoutes
import Lax808846Proofs.Lib.Basic
import Mathlib.Tactic

/-!
# Prefix states for the physical fanout route loop

The physical loop uses a numeric occurrence cursor.  `stateAt` is the
current-continuation array after that many input occurrences; its next
predecessor is the current cell of the occurrence's source.  These
recurrences are identified with the semantic streaming algorithm.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace FanoutRoutePrefixState

open Lax808846Proofs.Reasoning.Lib

/-- Numeric current-continuation table after a prefix of occurrences. -/
def stateAt (source continuation initial : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => initial
  | i + 1 => upd (stateAt source continuation initial i)
      (source i) (continuation i)

/-- Input predecessor written at one numeric occurrence address. -/
def predecessorAt (source continuation initial : ℕ → ℕ) (i : ℕ) : ℕ :=
  stateAt source continuation initial i (source i)

/-- Streaming a concatenation is streaming the first list followed by
streaming the second from the resulting current-address table. -/
theorem scan_append {α W V : Type*} [DecidableEq W]
    (source : α → W) (continuation : α → V)
    (left right : List α) (current : W → V) :
    FanoutStreamingRoutes.scan source continuation current (left ++ right) =
      let first := FanoutStreamingRoutes.scan source continuation current left
      let second := FanoutStreamingRoutes.scan source continuation first.2 right
      (first.1 ++ second.1, second.2) := by
  induction left generalizing current with
  | nil => rfl
  | cons slot tail ih =>
      simp [FanoutStreamingRoutes.scan, ih]

/-- The physical cell-update function is ordinary function update. -/
theorem upd_eq_update (f : ℕ → ℕ) (i v : ℕ) :
    upd f i v = Function.update f i v := by
  funext j
  by_cases h : j = i <;> simp [upd, Function.update, h]

/-- The current-array recurrence is the final state of the streaming
pass over the corresponding numeric occurrence prefix. -/
theorem scan_range_state (source continuation initial : ℕ → ℕ) (k : ℕ) :
    (FanoutStreamingRoutes.scan source continuation initial (List.range k)).2 =
      stateAt source continuation initial k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ, scan_append]
      simp only [FanoutStreamingRoutes.scan, ih, stateAt]
      exact (upd_eq_update _ _ _).symm

/-- The predecessor table has exactly the values emitted by the
streaming pass, in the physical occurrence-cursor order. -/
theorem scan_range_predecessors
    (source continuation initial : ℕ → ℕ) (k : ℕ) :
    (FanoutStreamingRoutes.scan source continuation initial (List.range k)).1 =
      (List.range k).map
        (fun i => (i, predecessorAt source continuation initial i)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ, scan_append]
      simp [FanoutStreamingRoutes.scan, ih, scan_range_state,
        predecessorAt, List.map_append]

/-- Updating one current-address cell preserves a uniform value bound. -/
theorem stateAt_bounded
    (source continuation initial : ℕ → ℕ) (k bound : ℕ)
    (hInitial : ∀ u, initial u < bound)
    (hContinuation : ∀ i, i < k → continuation i < bound) :
    ∀ u, stateAt source continuation initial k u < bound := by
  induction k with
  | zero => exact hInitial
  | succ k ih =>
      have hprev := ih (fun i hi => hContinuation i (by omega))
      intro u
      dsimp [stateAt, upd]
      split_ifs
      · exact hContinuation k (by omega)
      · exact hprev u

/-- Physical arrays only represent old-wire addresses below `n`.
The same bound is preserved without making a claim about other cells. -/
theorem stateAt_bounded_on
    (source continuation initial : ℕ → ℕ) (k n bound : ℕ)
    (hInitial : ∀ u, u < n → initial u < bound)
    (hContinuation : ∀ i, i < k → continuation i < bound) :
    ∀ u, u < n → stateAt source continuation initial k u < bound := by
  induction k with
  | zero => exact hInitial
  | succ k ih =>
      have hprev := ih (fun i hi => hContinuation i (by omega))
      intro u hu
      dsimp [stateAt, upd]
      split_ifs
      · exact hContinuation k (by omega)
      · exact hprev u hu

end FanoutRoutePrefixState
end FairDivision.FE.Hardness
