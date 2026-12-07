import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZUpperApprovedSpending
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdUpperReferenceApprovers
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdUpperTargetValue
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimOne.HardnessThresholdClaimOneHighCrowding

/-!
# Actual upper-buyer approved spending in Claim 1

The constructed upper buyer values only its local high, middle, and
upper-reference groups. This module specializes the generic zero-mass-dual
and nearly-full-budget lemmas to that exact utility row. The positive price
floor on those three groups remains an explicit quantitative premise.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The three positive-value upper-buyer groups, in the square market. -/
noncomputable def upperApprovedGoodSet (hG : G.IsAdmissible)
    (v : Fin n) : Finset (Fin (s.marketSize G)) :=
  (s.goodSetFin G hG (s.highGoodSet G v) ∪
    s.goodSetFin G hG (s.middleGoodSet G v)) ∪
      s.goodSetFin G hG (s.upperReferenceGoodSet G v)

/-- The actual upper-buyer row is zero outside its three named groups. -/
theorem upperBuyerFin_zero_outsideApproved
    (hG : G.IsAdmissible) (v : Fin n)
    (i g : Fin (s.marketSize G))
    (hi : i ∈ s.buyerSetFin G (s.upperBuyerSet G v))
    (hg : g ∉ s.upperApprovedGoodSet G hG v) :
    s.marketValueFin G hG i g = 0 := by
  classical
  let b := (s.buyerEquivFin G).symm i
  let z := (s.goodEquivFin G hG).symm g
  have hb : s.buyerRole G b = .upper v :=
    (s.mem_upperBuyerSet_iff_buyerRole G v b).mp
      ((s.mem_buyerSetFin_iff G (s.upperBuyerSet G v) i).mp hi)
  have hH : s.goodRole G z ≠ .high v := by
    intro hrole
    have hmem : g ∈ s.goodSetFin G hG (s.highGoodSet G v) :=
      (s.mem_goodSetFin_iff G hG (s.highGoodSet G v) g).mpr
        ((s.mem_highGoodSet_iff_goodRole G v z).mpr hrole)
    exact hg (Finset.mem_union.mpr (Or.inl
      (Finset.mem_union.mpr (Or.inl hmem))))
  have hM : s.goodRole G z ≠ .middle v := by
    intro hrole
    have hmem : g ∈ s.goodSetFin G hG (s.middleGoodSet G v) :=
      (s.mem_goodSetFin_iff G hG (s.middleGoodSet G v) g).mpr
        ((s.mem_middleGoodSet_iff_goodRole G v z).mpr hrole)
    exact hg (Finset.mem_union.mpr (Or.inl
      (Finset.mem_union.mpr (Or.inr hmem))))
  have hU : s.goodRole G z ≠ .upperReference v := by
    intro hrole
    have hmem : g ∈ s.goodSetFin G hG (s.upperReferenceGoodSet G v) :=
      (s.mem_goodSetFin_iff G hG (s.upperReferenceGoodSet G v) g).mpr
        ((s.mem_upperReferenceGoodSet_iff_goodRole G v z).mpr hrole)
    exact hg (Finset.mem_union.mpr (Or.inr hmem))
  change ((s.marketUtility G b z : ℚ) : ℝ) = 0
  have hz : s.marketUtility G b z = 0 := by
    simp [marketUtility, hb, hH, hM, hU]
  exact_mod_cast hz

/-- A common optimal dual for actual upper buyers has zero mass multiplier
once all three of their approved groups are priced above `1+d`. -/
theorem upperBuyerCommonDual_mu_zero_of_approvedFloor
    (hG : G.IsAdmissible) (v : Fin n)
    (d : ℝ) (hd : 0 < d)
    (p : Fin (s.marketSize G) → ℝ)
    (hp : ∀ g, 0 ≤ p g)
    (hpriced : ∀ g ∈ s.upperApprovedGoodSet G hG v,
      1 + d ≤ p g)
    (β μ : ℝ)
    (hdual : ∀ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p β μ) :
    μ = 0 := by
  classical
  have hI : (s.buyerSetFin G (s.upperBuyerSet G v)).Nonempty := by
    apply Finset.card_pos.mp
    rw [s.buyerSetFin_card G, s.upperBuyerSet_card G v]
    have hko := s.upperBuyerPopulation_ge_thousand G hG v
    omega
  obtain ⟨i, hi⟩ := hI
  apply hzOptimalDual_mu_zero_of_approvedPriceFloor d hd
    (s.marketValueFin G hG i) p β μ hp ?_ (hdual i hi)
  intro g hnonzero
  have hg : g ∈ s.upperApprovedGoodSet G hG v := by
    by_contra hnot
    exact hnonzero (s.upperBuyerFin_zero_outsideApproved
      G hG v i g hi hnot)
  exact hpriced g hg

/-- The actual upper-buyer population spends at least 90% of its budgets
on high, middle, and upper-reference goods. -/
theorem upperBuyerFin_approvedExpenditure_ge_nineTenths
    (hG : G.IsAdmissible) (v : Fin n)
    (ε : ℝ) (hε : 0 ≤ ε) (hεhi : ε ≤ 1 / 50)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (β μ : ℝ)
    (hdual : ∀ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p β μ)
    (hμ : μ = 0) (hβ : 1 / 5 ≤ β) :
    ((s.upperBuyerSet G v).card : ℝ) * (9 / 10) ≤
      ∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
        ∑ g ∈ s.upperApprovedGoodSet G hG v, p g * x i g := by
  have hraw := hzPopulation_approvedExpenditure_ge_nineTenths
    ε hε hεhi (s.marketValueFin G hG) x p hHZ
    (s.buyerSetFin G (s.upperBuyerSet G v))
    (s.upperApprovedGoodSet G hG v) β μ hdual hμ hβ
    (fun i hi g hg => s.upperBuyerFin_zero_outsideApproved
      G hG v i g hi hg)
  rw [s.buyerSetFin_card G] at hraw
  exact hraw

end ThresholdMarketScale
end FairDivision.FE.Hardness
