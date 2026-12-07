import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutPath
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic

/-!
# One-pass construction of all PURIFY-comb predecessor routes

A physical fanout producer keeps one current continuation address per
old wire.  It visits the gate-major input occurrences once, emits the
current address for that occurrence's source, and replaces that one
current address by the occurrence's continuation output.  The two
invariants below identify this streaming algorithm with every tagged
semantic fanout path and its terminal sink.  No repeated search of an
occurrence list is needed by the implementation.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace FanoutStreamingRoutes

variable {α W V : Type*} [DecidableEq W]

/-- Each visited occurrence emits its own predecessor and updates
only the current continuation of its source wire. -/
def scan (source : α → W) (continuation : α → V) :
    (W → V) → List α → List (α × V) × (W → V)
  | current, [] => ([], current)
  | current, slot :: tail =>
      let rest := scan source continuation
        (Function.update current (source slot) (continuation slot)) tail
      ((slot, current (source slot)) :: rest.1, rest.2)

/-- Restricting the emitted stream to one source gives exactly the
ordered PURIFY-comb edges in that source's filtered occurrence list. -/
theorem scan_edges (source : α → W) (continuation : α → V)
    (slots : List α) (current : W → V) (u : W) :
    ((scan source continuation current slots).1.filter
      (fun pair => decide (source pair.1 = u))) =
      FanoutPath.edges (current u) continuation
        (slots.filter (fun slot => decide (source slot = u))) := by
  induction slots generalizing current with
  | nil => rfl
  | cons slot tail ih =>
      by_cases hsource : source slot = u
      · simpa [scan, hsource, FanoutPath.edges,
          Function.update_self] using
          congrArg (List.cons (slot, current u))
            (ih (Function.update current (source slot)
              (continuation slot)))
      · have hother : u ≠ source slot := by
          intro heq
          exact hsource heq.symm
        simpa [scan, hsource, Function.update_of_ne hother] using
          ih (Function.update current (source slot) (continuation slot))

/-- The final current address of each old wire is its semantic sink:
the last continuation if it has consumers, and its old root otherwise. -/
theorem scan_terminal (source : α → W) (continuation : α → V)
    (slots : List α) (current : W → V) (u : W) :
    (scan source continuation current slots).2 u =
      FanoutPath.terminal (current u) continuation
        (slots.filter (fun slot => decide (source slot = u))) := by
  induction slots generalizing current with
  | nil => rfl
  | cons slot tail ih =>
      by_cases hsource : source slot = u
      · simpa [scan, hsource, FanoutPath.terminal,
          Function.update_self] using
          ih (Function.update current (source slot) (continuation slot))
      · have hother : u ≠ source slot := by
          intro heq
          exact hsource heq.symm
        simpa [scan, hsource, Function.update_of_ne hother] using
          ih (Function.update current (source slot) (continuation slot))

/-- The streaming pass emits exactly one descriptor input per raw
input occurrence. -/
theorem scan_length (source : α → W) (continuation : α → V)
    (slots : List α) (current : W → V) :
    (scan source continuation current slots).1.length = slots.length := by
  induction slots generalizing current with
  | nil => rfl
  | cons slot tail ih =>
      simp [scan, ih]

/-- Output keys retain the global gate-major order. -/
theorem scan_keys (source : α → W) (continuation : α → V)
    (slots : List α) (current : W → V) :
    (scan source continuation current slots).1.map Prod.fst = slots := by
  induction slots generalizing current with
  | nil => rfl
  | cons slot tail ih =>
      simp [scan, ih]

end FanoutStreamingRoutes
end FairDivision.FE.Hardness
