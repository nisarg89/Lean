import BalancedFairDivision.Addendum.PoolExchangeConnectivity

/-! Bundle and residual sizes for one augmented exchange. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ItemsThreeExchangeArithmetic

open PoolExchangeConnectivity

theorem exchange_cardinality {stock : Finset ℕ} {credit : Bool} {r : ℕ}
    {left right : AugmentedBase} (step : AugmentedStep stock credit r left right) :
    (left.real ∪ right.real).card + (if left.dummy || right.dummy then 1 else 0) = r + 1 ∧
    ((left.real ∪ right.real) \ left.real).card ≤ 1 ∧
    ((left.real ∪ right.real) \ right.real).card ≤ 1 ∧
    ((left.dummy || right.dummy) = false →
      (left.real \ (left.real ∩ right.real)).card = 1 ∧
      (right.real \ (left.real ∩ right.real)).card = 1 ∧
      (left.real ∩ right.real).card + 1 = r) := by
  obtain ⟨leftValid, rightValid, move⟩ := step
  cases move with
  | @real dummy L R exchange =>
      have leftCount := leftValid.card_eq
      have fromLeft := Finset.card_sdiff_add_card_inter L R
      have fromRight := Finset.card_sdiff_add_card_inter R L
      have unionCount := Finset.card_union_add_card_inter L R
      rw [exchange.remove_one] at fromLeft
      rw [exchange.add_one, Finset.inter_comm R L] at fromRight
      change L.card + (if dummy then 1 else 0) = r at leftCount
      refine ⟨?_, ?_, ?_, ?_⟩
      · change (L ∪ R).card + (if dummy || dummy then 1 else 0) = r + 1
        cases dummy <;> simp at leftCount ⊢ <;> omega
      · change ((L ∪ R) \ L).card ≤ 1
        simp only [Finset.union_sdiff_left, exchange.add_one, le_refl]
      · change ((L ∪ R) \ R).card ≤ 1
        simp only [Finset.union_sdiff_right, exchange.remove_one, le_refl]
      · intro noDummy
        change (dummy || dummy) = false at noDummy
        have d : dummy = false := by simpa using noDummy
        change (L \ (L ∩ R)).card = 1 ∧ (R \ (L ∩ R)).card = 1 ∧ (L ∩ R).card + 1 = r
        rw [Finset.sdiff_inter_self_left, Finset.sdiff_inter_self_right,
          exchange.remove_one, exchange.add_one]
        simp [d] at leftCount
        omega
  | @dropDummy B g fresh =>
      have subset : B ⊆ insert g B := Finset.subset_insert _ _
      have single : (insert g B \ B).card = 1 := by
        simp [Finset.insert_sdiff_of_notMem _ fresh]
      have full : (insert g B).card = r := by simpa using rightValid.card_eq
      change (B ∪ insert g B).card + 1 = r + 1 ∧
        ((B ∪ insert g B) \ B).card ≤ 1 ∧
        ((B ∪ insert g B) \ insert g B).card ≤ 1 ∧ (true = false → _)
      simp [Finset.union_eq_right.mpr subset, single, full]
  | @takeDummy B g fresh =>
      have subset : B ⊆ insert g B := Finset.subset_insert _ _
      have single : (insert g B \ B).card = 1 := by
        simp [Finset.insert_sdiff_of_notMem _ fresh]
      have full : (insert g B).card = r := by simpa using leftValid.card_eq
      change (insert g B ∪ B).card + 1 = r + 1 ∧
        ((insert g B ∪ B) \ insert g B).card ≤ 1 ∧
        ((insert g B ∪ B) \ B).card ≤ 1 ∧ (true = false → _)
      simp [Finset.union_eq_left.mpr subset, single, full]


end FairDivision.BF.Addendum.ItemsThreeExchangeArithmetic
