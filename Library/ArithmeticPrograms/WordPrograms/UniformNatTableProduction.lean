import Mathlib.Data.List.GetD
import ArithmeticPrograms.WordPrograms.UniformNatTable

/-!
# Exact canonical output equations for the actual FP table producer

These lemmas identify literal emitted fields, rather than treating the FP
producer as an abstract implementation promise.

-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformNatTable

open Complexity

abbrev Word := List Bool

theorem produce_slot (W n value : Word → ℕ) (z : Word) (i : ℕ) (hi : i < n z)
    (hValue : value (pair z (List.replicate i true)) ≤ W z) :
    slot (produce W n value z) i = value (pair z (List.replicate i true)) := by
  rw [produce_eq, slot_encode]
  · simpa [List.getD_eq_getElem, hi] using min_eq_left hValue
  · simpa using hi

theorem produce_eq_encode (W n value : Word → ℕ) (z : Word) (values : List ℕ)
    (hLength : values.length = n z)
    (hFields : ∀ i < n z, value (pair z (List.replicate i true)) = values.getD i 0) :
    produce W n value z = encode (W z) values := by
  rw [produce_eq]
  congr 1
  apply List.ext_getElem
  · simp [hLength]
  · intro i hLeft hRight
    have hi : i < n z := by simpa using hLeft
    have h := hFields i hi
    simpa [List.getElem_map, List.getElem_range, List.getD_eq_getElem, hRight] using h

theorem produce_fields_fit (W n value : Word → ℕ) (z : Word)
    (hValues : ∀ i < n z, value (pair z (List.replicate i true)) ≤ W z) :
    ∀ v ∈ ((List.range (n z)).map fun i => value (pair z (List.replicate i true))), v ≤ W z := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
  exact hValues i (List.mem_range.mp hi)

end FairDivision.Optimization.UniformNatTable
