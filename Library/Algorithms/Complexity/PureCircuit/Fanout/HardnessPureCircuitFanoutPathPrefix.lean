import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutLookup
import Mathlib.Tactic

/-!
# Prefix accumulator values of a finite fanout or sink path

A physical path writer carries one current wire address.  Before
position `i`, that address is the terminal of the first `i` keys; after
position `i`, it is the new continuation.  These lemmas connect that
loop invariant to the existing total semantic path lookup.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace FanoutPath

variable {α V : Type*} [DecidableEq α]

@[simp] theorem edges_length (root : V) (continuation : α → V) (keys : List α) :
    (edges root continuation keys).length=keys.length := by
  simpa only [List.length_map] using congrArg List.length (edges_keys root continuation keys)

theorem edges_at (root : V) (continuation : α → V)
    (keys : List α) (i : ℕ) (hi : i < keys.length) :
    (edges root continuation keys)[i]'(by simpa only [edges_length] using hi) =
      (keys[i], terminal root continuation (keys.take i)) := by
  induction keys generalizing root i with
  | nil => simp at hi
  | cons key tail ih =>
      cases i with
      | zero => rfl
      | succ i =>
          simpa [edges, terminal] using
            ih (continuation key) i (by simpa using hi)

theorem terminal_take_succ (root : V) (continuation : α → V)
    (keys : List α) (i : ℕ) (hi : i < keys.length) :
    terminal root continuation (keys.take (i + 1)) = continuation keys[i] := by
  induction keys generalizing root i with
  | nil => simp at hi
  | cons key tail ih =>
      cases i with
      | zero => rfl
      | succ i =>
          simpa [terminal] using
            ih (continuation key) i (by simpa using hi)

/-- The physical accumulator before a key is exactly the semantic
input wire returned by that key's duplicate-free path lookup. -/
theorem inputWire_at_eq_terminal_take
    (root : V) (continuation : α → V)
    (keys : List α) (hKeys : keys.Nodup)
    (i : ℕ) (hi : i < keys.length) :
    inputWire root continuation keys keys[i] =
      terminal root continuation (keys.take i) := by
  have hLength : (edges root continuation keys).length = keys.length := by
    have h := congrArg List.length (edges_keys root continuation keys)
    simpa using h
  have hMem : (keys[i], terminal root continuation (keys.take i)) ∈
      edges root continuation keys := by
    rw [← edges_at root continuation keys i hi]
    exact List.getElem_mem (by omega)
  have hLookup := lookup_eq_some_of_mem_nodupKeys keys[i]
    (terminal root continuation (keys.take i))
    (edges root continuation keys)
    (by simpa [edges_keys] using hKeys) hMem
  simp [inputWire, hLookup]

end FanoutPath
end FairDivision.FE.Hardness
