import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnNestedDimensionTag
import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnRecursiveState

/-!
# Flat words for nested Kuhn cells and the external source

A graph vertex is serialized as one source bit, a binary face index, and a
zero-padded cell payload. The projections below recover the tag and payload
from the flat word. Validation, full state decoding, and FP cost are later
steps.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- Canonical word for a positive-dimensional nested Kuhn cell. -/
def kuhnNestedCellWord {n q : ℕ} (j : Fin n)
    (c : Cell (j.val + 1) q) : EOLWord (kuhnNestedWordBits n q) :=
  Fin.append
    (Fin.append (fun _ : Fin 1 => false) (kuhnNestedDimensionBits j))
    (kuhnNestedCellPayload j c)

/-- Canonical word for the external source. Its source flag is true and all
other bits are zero. -/
def kuhnNestedSourceWord (n q : ℕ) : EOLWord (kuhnNestedWordBits n q) :=
  Fin.append
    (Fin.append (fun _ : Fin 1 => true)
      (fun _ : Fin (Nat.size n) => false))
    (fun _ : Fin ((n + 1) * Nat.size q + n * Nat.size n) => false)

/-- Read the source flag from a flat nested-state word. -/
def kuhnNestedWordSourceFlag {n q : ℕ}
    (w : EOLWord (kuhnNestedWordBits n q)) : Bool :=
  w ⟨0, kuhnNestedWordBits_pos n q⟩

/-- Read the fixed-width dimension field from a flat nested-state word. -/
def kuhnNestedWordDimension {n q : ℕ}
    (w : EOLWord (kuhnNestedWordBits n q)) : EOLWord (Nat.size n) :=
  fun i => w (Fin.castAdd ((n + 1) * Nat.size q + n * Nat.size n)
    (Fin.natAdd 1 i))

/-- Read the common-width cell payload from a flat nested-state word. -/
def kuhnNestedWordPayload {n q : ℕ}
    (w : EOLWord (kuhnNestedWordBits n q)) :
    EOLWord ((n + 1) * Nat.size q + n * Nat.size n) :=
  fun i => w (Fin.natAdd (1 + Nat.size n) i)

/-- The dimension projection recovers a cell's binary tag. -/
theorem kuhnNestedWordDimension_cell {n q : ℕ} (j : Fin n)
    (c : Cell (j.val + 1) q) :
    kuhnNestedWordDimension (kuhnNestedCellWord j c) =
      kuhnNestedDimensionBits j := by
  funext i
  simp [kuhnNestedWordDimension, kuhnNestedCellWord]

/-- The payload projection recovers the cell's zero-padded word. -/
theorem kuhnNestedWordPayload_cell {n q : ℕ} (j : Fin n)
    (c : Cell (j.val + 1) q) :
    kuhnNestedWordPayload (kuhnNestedCellWord j c) =
      kuhnNestedCellPayload j c := by
  funext i
  simp [kuhnNestedWordPayload, kuhnNestedCellWord]

/-- The external source's flag is distinct from every cell's flag. -/
theorem kuhnNestedSourceFlag_true (n q : ℕ) :
    kuhnNestedWordSourceFlag (kuhnNestedSourceWord n q) = true := by
  change (Fin.append
    (Fin.append (fun _ : Fin 1 => true)
      (fun _ : Fin (Nat.size n) => false))
    (fun _ : Fin ((n + 1) * Nat.size q + n * Nat.size n) => false))
    (Fin.castAdd _ (Fin.castAdd _ (0 : Fin 1))) = true
  rw [Fin.append_left, Fin.append_left]

theorem kuhnNestedCellFlag_false {n q : ℕ} (j : Fin n)
    (c : Cell (j.val + 1) q) :
    kuhnNestedWordSourceFlag (kuhnNestedCellWord j c) = false := by
  change (Fin.append
    (Fin.append (fun _ : Fin 1 => false) (kuhnNestedDimensionBits j))
    (kuhnNestedCellPayload j c))
    (Fin.castAdd _ (Fin.castAdd _ (0 : Fin 1))) = false
  rw [Fin.append_left, Fin.append_left]

/-- The external source never aliases a nested cell word. -/
theorem kuhnNestedSourceWord_ne_cell {n q : ℕ} (j : Fin n)
    (c : Cell (j.val + 1) q) :
    kuhnNestedSourceWord n q ≠ kuhnNestedCellWord j c := by
  intro h
  have hf := congrArg kuhnNestedWordSourceFlag h
  rw [kuhnNestedSourceFlag_true, kuhnNestedCellFlag_false] at hf
  cases hf

/-- Equal cell words must have the same nested face index. -/
theorem kuhnNestedCellWord_dimension_eq {n q : ℕ}
    (j k : Fin n) (c : Cell (j.val + 1) q)
    (d : Cell (k.val + 1) q)
    (h : kuhnNestedCellWord j c = kuhnNestedCellWord k d) : j = k := by
  have ht := congrArg kuhnNestedWordDimension h
  rw [kuhnNestedWordDimension_cell, kuhnNestedWordDimension_cell] at ht
  have hp := congrArg kuhnNestedDimensionFromBits? ht
  simpa only [kuhnNestedDimensionFromBits?_encode, Option.some.injEq] using hp

/-- At one fixed face index, distinct cells have distinct flat words. -/
theorem kuhnNestedCellWord_injective {n q : ℕ} (j : Fin n) :
    Function.Injective (fun c : Cell (j.val + 1) q => kuhnNestedCellWord j c) := by
  intro c d h
  have hp := congrArg kuhnNestedWordPayload h
  rw [kuhnNestedWordPayload_cell, kuhnNestedWordPayload_cell] at hp
  have ht := congrArg (eolWordTrim (kuhnCellWordBits_le_nested (q := q) j)) hp
  rw [kuhnNestedCellPayload_trim, kuhnNestedCellPayload_trim] at ht
  exact kuhnCellWord_injective ht

/-- Serialize the external source or a dimension-tagged nested cell. -/
def kuhnRecursiveStateWord {n q : ℕ}
    (s : KuhnRecursiveState n q) : EOLWord (kuhnNestedWordBits n q) :=
  match s with
  | none => kuhnNestedSourceWord n q
  | some ⟨j, c⟩ => kuhnNestedCellWord j c

/-- The fixed-width serialization distinguishes every mathematical graph
state, including the external source. -/
theorem kuhnRecursiveStateWord_injective {n q : ℕ} :
    Function.Injective (kuhnRecursiveStateWord (n := n) (q := q)) := by
  intro s t h
  cases s with
  | none =>
      cases t with
      | none => rfl
      | some t =>
          obtain ⟨j, c⟩ := t
          exact False.elim ((kuhnNestedSourceWord_ne_cell j c) h)
  | some s =>
      obtain ⟨j, c⟩ := s
      cases t with
      | none =>
          exact False.elim ((kuhnNestedSourceWord_ne_cell j c) h.symm)
      | some t =>
          obtain ⟨k, d⟩ := t
          have hj : j = k := kuhnNestedCellWord_dimension_eq j k c d h
          cases hj
          have hc : c = d := kuhnNestedCellWord_injective j h
          cases hc
          rfl

end FairDivision.FE
