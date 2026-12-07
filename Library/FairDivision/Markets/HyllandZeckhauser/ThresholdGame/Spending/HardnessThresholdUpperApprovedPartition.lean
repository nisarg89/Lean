import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdUpperApprovedSpendingFromHZ

/-!
# Upper-buyer approved-group expenditure partition

The three positive-value good groups of an actual upper buyer have distinct
market role tags. This makes the approved-spending theorem exactly the sum
of high, middle, and upper-reference expenditure, with no unnamed residual.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The high and middle groups have different role tags. -/
theorem highGoodSetFin_disjoint_middleGoodSetFin
    (hG : G.IsAdmissible) (v : Fin n) :
    Disjoint (s.goodSetFin G hG (s.highGoodSet G v))
      (s.goodSetFin G hG (s.middleGoodSet G v)) := by
  apply Finset.disjoint_left.mpr
  intro g hgH hgM
  let z := (s.goodEquivFin G hG).symm g
  have hH : s.goodRole G z = .high v :=
    (s.mem_highGoodSet_iff_goodRole G v z).mp
      ((s.mem_goodSetFin_iff G hG (s.highGoodSet G v) g).mp hgH)
  have hM : s.goodRole G z = .middle v :=
    (s.mem_middleGoodSet_iff_goodRole G v z).mp
      ((s.mem_goodSetFin_iff G hG (s.middleGoodSet G v) g).mp hgM)
  rw [hH] at hM
  cases hM

/-- Neither high nor middle goods belong to the upper-reference group. -/
theorem highMiddleGoodSetFin_disjoint_upperReferenceGoodSetFin
    (hG : G.IsAdmissible) (v : Fin n) :
    Disjoint
      (s.goodSetFin G hG (s.highGoodSet G v) ∪
        s.goodSetFin G hG (s.middleGoodSet G v))
      (s.goodSetFin G hG (s.upperReferenceGoodSet G v)) := by
  apply Finset.disjoint_left.mpr
  intro g hg hU
  let z := (s.goodEquivFin G hG).symm g
  have hUr : s.goodRole G z = .upperReference v :=
    (s.mem_upperReferenceGoodSet_iff_goodRole G v z).mp
      ((s.mem_goodSetFin_iff G hG (s.upperReferenceGoodSet G v) g).mp hU)
  rcases Finset.mem_union.mp hg with hH | hM
  · have hHr : s.goodRole G z = .high v :=
      (s.mem_highGoodSet_iff_goodRole G v z).mp
        ((s.mem_goodSetFin_iff G hG (s.highGoodSet G v) g).mp hH)
    rw [hHr] at hUr
    cases hUr
  · have hMr : s.goodRole G z = .middle v :=
      (s.mem_middleGoodSet_iff_goodRole G v z).mp
        ((s.mem_goodSetFin_iff G hG (s.middleGoodSet G v) g).mp hM)
    rw [hMr] at hUr
    cases hUr

/-- Pointwise partition of the approved spending, valid for every row. -/
theorem upperApprovedGoodSet_expenditure_eq_three_groups
    (hG : G.IsAdmissible) (v : Fin n)
    (i : Fin (s.marketSize G))
    (p : Fin (s.marketSize G) → ℝ)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ) :
    (∑ g ∈ s.upperApprovedGoodSet G hG v, p g * x i g) =
      (∑ g ∈ s.goodSetFin G hG (s.highGoodSet G v), p g * x i g) +
      (∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v), p g * x i g) +
      (∑ g ∈ s.goodSetFin G hG (s.upperReferenceGoodSet G v),
        p g * x i g) := by
  classical
  unfold upperApprovedGoodSet
  rw [Finset.sum_union
      (s.highMiddleGoodSetFin_disjoint_upperReferenceGoodSetFin G hG v),
    Finset.sum_union (s.highGoodSetFin_disjoint_middleGoodSetFin G hG v)]

/-- The population approved-spending lower bound has exactly three
named recipients. -/
theorem upperBuyerFin_approvedExpenditure_eq_three_groups
    (hG : G.IsAdmissible) (v : Fin n)
    (p : Fin (s.marketSize G) → ℝ)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ) :
    (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
      ∑ g ∈ s.upperApprovedGoodSet G hG v, p g * x i g) =
      (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.highGoodSet G v), p g * x i g) +
      (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v), p g * x i g) +
      (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.upperReferenceGoodSet G v),
          p g * x i g) := by
  classical
  simp_rw [s.upperApprovedGoodSet_expenditure_eq_three_groups G hG v]
  simp only [Finset.sum_add_distrib]


end ThresholdMarketScale
end FairDivision.FE.Hardness
