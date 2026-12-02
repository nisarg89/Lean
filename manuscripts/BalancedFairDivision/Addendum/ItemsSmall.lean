import BalancedFairDivision.Addendum.TwoAgentProtocol
import BalancedFairDivision.Addendum.SmallAgentBaseCases

/-! The two-agent case of `thm:items-small` and two finite corollaries.
`SmallThreeAllItems` and `FourAgentTorusFamily` give the other cases at every item count. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ItemsSmall

open FairDivision FairDivision.BF.Addendum

theorem items_small_two_agents (m : ℕ) (v : Fin 2 → Finset (Fin m) → ℝ) :
    ∃ A : Allocation 2 m, IsBalanced A ∧ IsIntervalConnected 2 A ∧ IsEF11 v A :=
  let r := (twoAgentProtocol m).run v
  ⟨r.1, (twoAgentProtocol_spec v).1, (twoAgentProtocol_spec v).2.1,
    (twoAgentProtocol_spec v).2.2.1⟩

theorem items_small_three_of_le_six (m : ℕ) (hm : m ≤ 6)
    (v : Fin 3 → Finset (Fin m) → ℝ) :
    ∃ A : Allocation 3 m, IsBalanced A ∧ IsIntervalConnected 2 A ∧ IsEF11 v A :=
  SmallAgentBaseCases.three_of_items_le_six hm v

theorem items_small_four_of_le_eight (m : ℕ) (hm : m ≤ 8)
    (v : Fin 4 → Finset (Fin m) → ℝ) :
    ∃ A : Allocation 4 m, IsBalanced A ∧ IsIntervalConnected 2 A ∧ IsEF11 v A :=
  SmallAgentBaseCases.four_of_items_le_eight hm v

end FairDivision.BF.Addendum.ItemsSmall
