import BalancedFairDivision.Addendum.ItemsSmall
import BalancedFairDivision.Addendum.SmallThreeAllItems
import BalancedFairDivision.Addendum.FourAgentTorusFamily

/-! `thm:items-small`: balanced two-interval EF[1,1] for two, three, or four agents. -/

set_option autoImplicit false

namespace FairDivision.BF.Headlines

open FairDivision FairDivision.BF.Addendum

theorem items_small (n m : ℕ) (hn : n = 2 ∨ n = 3 ∨ n = 4)
    (v : Fin n → Finset (Fin m) → ℝ) :
    ∃ A : Allocation n m, IsBalanced A ∧ IsIntervalConnected 2 A ∧ IsEF11 v A := by
  rcases hn with rfl | rfl | rfl
  · exact ItemsSmall.items_small_two_agents m v
  · exact SmallThreeAllItems.three_agents_all_m m v
  · exact FourAgentTorusFamily.four_agents_balanced_two_interval_ef11 v

end FairDivision.BF.Headlines
