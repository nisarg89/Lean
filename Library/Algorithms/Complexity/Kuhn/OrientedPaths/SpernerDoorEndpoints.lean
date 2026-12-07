import Algorithms.Complexity.Kuhn.Triangulation.SpernerND

/-!
# Local door endpoints for an effective Sperner path

The imported abstract pseudomanifold source supplies the finite counting
argument. These corollaries state the exact local endpoint predicate needed by
a directed End-of-Line construction. They do not yet build the orientation,
canonical boundary source, geometric grid, or successor/predecessor circuits.
-/

set_option autoImplicit false

namespace FairDivision.FE

open SpernerND

/-- A top simplex has exactly one door precisely when it is fully labeled. -/
theorem panchromatic_iff_one_door {α : Type*} [DecidableEq α]
    {n : ℕ} (c : α → Fin (n + 1)) (t : Finset α)
    (ht : t.card = n + 1) :
    isPanchromatic c t ↔ simplexDoorCount c t = 1 := by
  constructor
  · intro hp
    rw [simplexDoorCount_eq_card_filter c ht]
    exact card_filter_door_of_panchromatic c ht hp
  · intro hone
    by_contra hp
    rw [simplexDoorCount_eq_card_filter c ht] at hone
    rcases card_filter_door_of_not_panchromatic c ht hp with h | h <;>
      omega

/-- Every top simplex has at most two qualifying doors. -/
theorem simplex_door_count_le_two {α : Type*} [DecidableEq α]
    {n : ℕ} (c : α → Fin (n + 1)) (t : Finset α)
    (ht : t.card = n + 1) :
    simplexDoorCount c t ≤ 2 := by
  by_cases hp : isPanchromatic c t
  · rw [(panchromatic_iff_one_door c t ht).mp hp]
    omega
  · rw [simplexDoorCount_eq_card_filter c ht]
    rcases card_filter_door_of_not_panchromatic c ht hp with h | h <;>
      omega

end FairDivision.FE
