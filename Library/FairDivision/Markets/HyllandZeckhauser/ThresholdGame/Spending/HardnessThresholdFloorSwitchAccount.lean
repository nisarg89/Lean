import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimThree.HardnessThresholdClaimThreeFloorSwitch
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdLowerTargetBudget
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoMiddleClearing
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Accounts.HardnessThresholdConcreteTargetAccount

/-!
# Floor-buyer switch expenditure is the target-account floor payment

The actual floor target payment in Claim 3 is exactly the reduced-slack
switch's low-plus-middle expenditure. The proof uses the literal buyer
role filter and disjoint low/middle good groups. This removes an abstract
payment-identification premise from the final decoder.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

theorem targetFloorPaymentFin_eq_switchExpenditure
    (hG : G.IsAdmissible) (v : Fin n)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ) :
    s.targetFloorPaymentFin G hG v x p =
      ∑ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
        ∑ g ∈
          s.goodSetFin G hG (s.lowGoodSet G v) ∪
            s.goodSetFin G hG (s.middleGoodSet G v),
          x i g * p g := by
  classical
  let I := s.buyerSetFin G (s.floorBuyerSet G v)
  let L := s.goodSetFin G hG (s.lowGoodSet G v)
  let M := s.goodSetFin G hG (s.middleGoodSet G v)
  have hdisj : Disjoint L M :=
    s.lowGoodSetFin_disjoint_middleGoodSetFin G hG v
  have hrole := s.middleTargetFloorPayers_eq_named G v
  calc
    s.targetFloorPaymentFin G hG v x p =
        (∑ i ∈ I, ∑ g ∈ L, p g * x i g) +
          (∑ i ∈ I, ∑ g ∈ M, p g * x i g) := by
            simp only [targetFloorPaymentFin, targetPaymentFin, hrole,
              I, L, M]
    _ = ∑ i ∈ I, ∑ g ∈ L ∪ M, p g * x i g := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      exact (Finset.sum_union hdisj).symm
    _ = ∑ i ∈ I, ∑ g ∈ L ∪ M, x i g * p g := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro g hg
      ring

end ThresholdMarketScale
end FairDivision.FE.Hardness
