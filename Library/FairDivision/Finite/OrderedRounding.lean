import FairDivision.Finite.OrderedBundles

/-! Finite ordered stock and rounding configurations with a dummy-credit budget. -/

set_option autoImplicit false

namespace FairDivision.Finite.OrderedRounding

open scoped BigOperators

/-- An admissible pool carries a set of real items and at most one dummy credit. -/
abbrev Pool (m short : ℕ) :=
  {pool : Finset (Fin m) × Fin 2 // HasAtMostIntervals 2 pool.1 ∧
    short ≤ pool.1.card + (pool.2 : ℕ)}

noncomputable instance (m short : ℕ) : Fintype (Pool m short) := Fintype.ofFinite _

/-- A rounding consists of disjoint item intervals in column order with enough items at each
position, counting dummy credits. The subtype order is inclusion in all columns and credits. -/
abbrev OrderedRounding {n columns : ℕ} (m short dummy : ℕ) (label : Fin columns → Fin n) :=
  {state : (Fin columns → Finset (Fin m)) × (Fin n → Fin 2) //
    (∀ c, HasAtMostIntervals 1 (state.1 c)) ∧
    (∀ c c', c < c' → ∀ g ∈ state.1 c, ∀ g' ∈ state.1 c', g < g') ∧
    (∀ position, short ≤ (∑ c, if label c = position then (state.1 c).card else 0) +
      (state.2 position : ℕ)) ∧
    (∑ position, (state.2 position : ℕ)) ≤ dummy}

noncomputable instance {n columns : ℕ} (m short dummy : ℕ) (label : Fin columns → Fin n) :
    Fintype (OrderedRounding m short dummy label) := Fintype.ofFinite _

end FairDivision.Finite.OrderedRounding
