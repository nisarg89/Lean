import Algorithms.Complexity.PureCircuit.Representation.HardnessPureCircuitFiniteValueReplacement
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Computable finite wire-value replacement

The source answer decoder repairs only a finite family of companion
wires. A finite scan of injective wire addresses has exactly the same
values as the semantic classical replacement, and therefore preserves
all existing repair lemmas.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Replace values at a finite family of wire addresses using a
computable scan over `Fin k`. -/
def replaceWireValuesFin
    {n k : ℕ}
    (value : Fin n → PureValue)
    (address : Fin k → Fin n)
    (replacement : Fin k → PureValue) :
    Fin n → PureValue := fun v =>
  let «matches» := Finset.univ.filter (fun i : Fin k => address i = v)
  if h : «matches».Nonempty then
    replacement («matches».min' h)
  else value v

/-- The finite scan writes the designated replacement. -/
theorem replaceWireValuesFin_at
    {n k : ℕ}
    (value : Fin n → PureValue)
    (address : Fin k → Fin n)
    (replacement : Fin k → PureValue)
    (hinj : Function.Injective address)
    (i : Fin k) :
    replaceWireValuesFin value address replacement (address i) =
      replacement i := by
  let «matches» := Finset.univ.filter
    (fun j : Fin k => address j = address i)
  have hnon : «matches».Nonempty := by
    refine ⟨i, ?_⟩
    simp [«matches»]
  have hmem := Finset.min'_mem «matches» hnon
  have haddr : address («matches».min' hnon) = address i :=
    (Finset.mem_filter.mp hmem).2
  have hmin : «matches».min' hnon = i := hinj haddr
  change (if h : «matches».Nonempty then
    replacement («matches».min' h) else value (address i)) =
      replacement i
  rw [dif_pos hnon, hmin]

/-- Unnamed wires retain their original values. -/
theorem replaceWireValuesFin_away
    {n k : ℕ}
    (value : Fin n → PureValue)
    (address : Fin k → Fin n)
    (replacement : Fin k → PureValue)
    (v : Fin n)
    (haway : ∀ i, address i ≠ v) :
    replaceWireValuesFin value address replacement v = value v := by
  let «matches» := Finset.univ.filter
    (fun i : Fin k => address i = v)
  have hnone : ¬ «matches».Nonempty := by
    rintro ⟨i, hi⟩
    exact haway i (Finset.mem_filter.mp hi).2
  change (if h : «matches».Nonempty then
    replacement («matches».min' h) else value v) = value v
  exact dif_neg hnone

/-- The finite scan is extensionally the same as the semantic
replacement after reindexing by a finite equivalence. -/
theorem replaceWireValuesFin_eq_replaceWireValues
    {n k : ℕ}
    (value : Fin n → PureValue)
    (address : Fin k → Fin n)
    (replacement : Fin k → PureValue)
    (hinj : Function.Injective address) :
    replaceWireValuesFin value address replacement =
      replaceWireValues value address replacement := by
  funext v
  by_cases h : ∃ i : Fin k, address i = v
  · obtain ⟨i, hi⟩ := h
    subst v
    rw [replaceWireValuesFin_at value address replacement hinj,
      replaceWireValues_at value address replacement hinj]
  · have haway : ∀ i, address i ≠ v := by
      intro i hi
      exact h ⟨i, hi⟩
    rw [replaceWireValuesFin_away value address replacement v haway,
      replaceWireValues_away value address replacement v haway]

end FairDivision.FE.Hardness
