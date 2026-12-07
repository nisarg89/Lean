import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutPath

/-!
# Executable lookup for path inputs

The gate array is indexed by an occurrence, while `FanoutPath.edges` is a
list in path order. This small lookup returns the preceding continuation
(or the original root for the first occurrence). It is defined recursively
on a finite list and does not use noncomputable choice.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace FanoutPath

variable {α V : Type*} [DecidableEq α]

/-- Return the value paired with the first matching key. -/
def lookup (key : α) : List (α × V) → Option V
  | [] => none
  | (a, v) :: tail => if key = a then some v else lookup key tail

/-- Every occurrence key in a duplicate-free path has a lookup value. -/
theorem lookup_edges_isSome (root : V) (cont : α → V)
    (occ : List α) (hnodup : occ.Nodup)
    (key : α) (hkey : key ∈ occ) :
    (lookup key (edges root cont occ)).isSome := by
  induction occ generalizing root key with
  | nil => simp at hkey
  | cons a tail ih =>
      obtain ⟨ha, htail⟩ := List.nodup_cons.mp hnodup
      rcases List.mem_cons.mp hkey with h | h
      · subst key
        simp [lookup, edges]
      · have hne : key ≠ a := by
          intro he
          exact ha (he ▸ h)
        simpa [lookup, edges, hne] using
          ih (root := cont a) (key := key) htail h

/-- A successful lookup is one of the listed key-value edges. -/
theorem lookup_some_mem (key : α) (value : V)
    (pairs : List (α × V))
    (h : lookup key pairs = some value) :
    (key, value) ∈ pairs := by
  induction pairs with
  | nil => simp [lookup] at h
  | cons pair tail ih =>
      obtain ⟨a, wire⟩ := pair
      by_cases he : key = a
      · have hw : wire = value := by simpa [lookup, he] using h
        subst key
        subst wire
        simp
      · have ht : lookup key tail = some value := by
          simpa [lookup, he] using h
        exact List.mem_cons_of_mem _ (ih ht)

/-- In a list with unique keys, the value of a listed pair is
exactly what finite lookup returns. -/
theorem lookup_eq_some_of_mem_nodupKeys
    (key : α) (value : V) (pairs : List (α × V))
    (hnodup : (pairs.map Prod.fst).Nodup)
    (hpair : (key, value) ∈ pairs) :
    lookup key pairs = some value := by
  induction pairs with
  | nil => simp at hpair
  | cons pair tail ih =>
      obtain ⟨a, wire⟩ := pair
      obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hnodup
      rcases List.mem_cons.mp hpair with hhead | hrest
      · have hka : key = a := congrArg Prod.fst hhead
        have hvw : value = wire := congrArg Prod.snd hhead
        simp [lookup, hka, hvw]
      · have hne : key ≠ a := by
          intro he
          subst key
          apply hnot
          exact List.mem_map.mpr ⟨(a, value), hrest, rfl⟩
        simpa [lookup, hne] using ih htail hrest

/-- The input wire assigned to a named path gate. The default only makes
the function total; it is never used for a slot in the occurrence list. -/
def inputWire (root : V) (cont : α → V)
    (occ : List α) (key : α) : V :=
  (lookup key (edges root cont occ)).getD root

/-- A listed occurrence's gate input is exactly the successful lookup. -/
theorem lookup_inputWire (root : V) (cont : α → V)
    (occ : List α) (hnodup : occ.Nodup)
    (key : α) (hkey : key ∈ occ) :
    lookup key (edges root cont occ) =
      some (inputWire root cont occ key) := by
  have hsome := lookup_edges_isSome root cont occ hnodup key hkey
  cases h : lookup key (edges root cont occ) with
  | none => simp [h] at hsome
  | some v => simp [inputWire, h]

/-- The chosen input for a listed occurrence is an actual path edge. -/
theorem inputWire_mem_edges (root : V) (cont : α → V)
    (occ : List α) (hnodup : occ.Nodup)
    (key : α) (hkey : key ∈ occ) :
    (key, inputWire root cont occ key) ∈ edges root cont occ := by
  exact lookup_some_mem key _ _
    (lookup_inputWire root cont occ hnodup key hkey)

end FanoutPath
end FairDivision.FE.Hardness
