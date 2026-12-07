import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZCheapHighFloor
import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZUpperZeroMassDual
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdUpperApprovedSpending
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdFloorClaimOneLower
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdUpperReferencePrice

/-!
# Independent approved-price floor for the actual upper buyers

The high group is expensive by the cheap-benchmark/small-supply argument,
without using an upper-buyer demand dual. The middle floor comes from the
floor buyers and their reference window, and the upper-reference floor
comes from its anchor population. These independent inequalities permit
the zero mass-dual multiplier needed by Claim 1 high-price crowding.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Outside its local high group, an upper buyer values a good at most
one half. This is the exact three-value market row. -/
theorem upperBuyerFin_value_le_half_offHigh
    (hG : G.IsAdmissible) (v : Fin n)
    (i g : Fin (s.marketSize G))
    (hi : i ∈ s.buyerSetFin G (s.upperBuyerSet G v))
    (hg : g ∉ s.goodSetFin G hG (s.highGoodSet G v)) :
    s.marketValueFin G hG i g ≤ 1 / 2 := by
  classical
  have hi' := (s.mem_buyerSetFin_iff G (s.upperBuyerSet G v) i).mp hi
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hi'
  let z := (s.goodEquivFin G hG).symm g
  have hz : s.goodRole G z ≠ .high v := by
    intro hrole
    have hmem : g ∈ s.goodSetFin G hG (s.highGoodSet G v) :=
      (s.mem_goodSetFin_iff G hG (s.highGoodSet G v) g).mpr
        ((s.mem_highGoodSet_iff_goodRole G v z).mpr hrole)
    exact hg hmem
  change ((s.marketUtility G ((s.buyerEquivFin G).symm i) z : ℚ) : ℝ) ≤ 1 / 2
  rw [← ha]
  have hq : s.marketUtility G
      (⟨v, .inr (.inl a)⟩ : s.ListedBuyer G) z ≤ (1 / 2 : ℚ) := by
    simp only [marketUtility, buyerRole]
    split_ifs <;> simp_all [hz]
  calc
    _ ≤ ((1 / 2 : ℚ) : ℝ) := Rat.cast_mono hq
    _ = 1 / 2 := by norm_num

/-- Every local high good costs strictly more than one. A cheap high good
would be a feasible utility-one benchmark for at least one thousand upper
buyers, but only thirty-two units of high goods exist. -/
theorem upperBuyerFin_highPrice_gt_one
    (hG : G.IsAdmissible) (v : Fin n)
    (ε : ℝ) (hεhi : ε ≤ 1 / 100)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p) :
    ∀ g ∈ s.goodSetFin G hG (s.highGoodSet G v), 1 < p g := by
  classical
  let I := s.buyerSetFin G (s.upperBuyerSet G v)
  let H := s.goodSetFin G hG (s.highGoodSet G v)
  have hCnat : 1000 ≤ I.card := by
    dsimp [I]
    rw [s.buyerSetFin_card G, s.upperBuyerSet_card G v]
    exact s.upperBuyerPopulation_ge_thousand G hG v
  have hC : (1000 : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast hCnat
  have hSnat : H.card = 32 := by
    dsimp [H]
    rw [s.goodSetFin_card G hG, s.highGoodSet_card G v]
    rfl
  have hS : (H.card : ℝ) = 32 := by
    rw [hSnat]
    norm_num
  have hfactor : (49 / 50 : ℝ) ≤ 1 - 2 * ε := by linarith
  have hI0 : (0 : ℝ) ≤ I.card := by positivity
  have hmul := mul_le_mul_of_nonneg_left hfactor hI0
  have hcapacity : (H.card : ℝ) < (I.card : ℝ) * (1 - 2 * ε) := by
    calc
      (H.card : ℝ) = 32 := hS
      _ < (1000 : ℝ) * (49 / 50) := by norm_num
      _ ≤ (I.card : ℝ) * (49 / 50) :=
        mul_le_mul_of_nonneg_right hC (by norm_num)
      _ ≤ (I.card : ℝ) * (1 - 2 * ε) := hmul
  exact hzHighPrice_gt_one_of_cheapBenchmark ε
    (s.marketValueFin G hG) x p hHZ I H
    (fun i hi g hg => s.upperBuyerFin_highValue G hG v i g hi hg)
    (fun i hi g hg => s.upperBuyerFin_value_le_half_offHigh
      G hG v i g hi hg)
    hcapacity

/-- The floor-buyer middle target inequality already puts every local
middle good strictly above one at the concrete `ε≤1/100` scale. -/
theorem upperBuyerFin_middlePrice_gt_one_of_floorRows
    (hG : G.IsAdmissible) (v : Fin n)
    (ε r : ℝ) (hε : 0 ≤ ε) (hεhi : ε ≤ 1 / 100)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceR : ∀ g ∈ s.goodSetFin G hG
      (s.floorReferenceGoodSet G v), p g = r) :
    ∀ g ∈ s.goodSetFin G hG (s.middleGoodSet G v), 1 < p g := by
  classical
  obtain ⟨i, hi⟩ := s.floorBuyerFin_population_nonempty G hG v
  have hLow : (s.goodSetFin G hG (s.lowGoodSet G v)).Nonempty := by
    apply Finset.card_pos.mp
    rw [s.goodSetFin_card G hG, s.lowGoodSet_card G v]
    unfold lowGoods
    omega
  obtain ⟨gL, hgL⟩ := hLow
  intro gM hgM
  have h := s.floorBuyerFin_referenceWindow_and_targetLower_of_uniform
    G hG v i gL gM hi hgL hgM ε r hε hεhi x p hHZ hpriceR
  nlinarith [h.1, h.2.2.2]

/-- The upper-reference anchor price floor supplies the third approved
price inequality, independently of the upper-buyer dual. -/
theorem upperBuyerFin_upperReferencePrice_gt_one
    (hG : G.IsAdmissible) (v : Fin n)
    (ε r : ℝ) (hε : ε ≤ 1 / 12)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceU : ∀ g ∈ s.goodSetFin G hG
      (s.upperReferenceGoodSet G v), p g = r) :
    ∀ g ∈ s.goodSetFin G hG (s.upperReferenceGoodSet G v), 1 < p g := by
  have hfloor := s.upperReferencePrice_ge_fourThird_of_uniform
    G hG v ε r hε x p hHZ hpriceU
  intro g hg
  rw [hpriceU g hg]
  linarith

/-- Every good valued by an upper buyer is strictly dearer than one,
using only independent market-price arguments. -/
theorem upperBuyerFin_approvedPrice_gt_one
    (hG : G.IsAdmissible) (v : Fin n)
    (ε rF rU : ℝ) (hε : 0 ≤ ε) (hεhi : ε ≤ 1 / 100)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceF : ∀ g ∈ s.goodSetFin G hG
      (s.floorReferenceGoodSet G v), p g = rF)
    (hpriceU : ∀ g ∈ s.goodSetFin G hG
      (s.upperReferenceGoodSet G v), p g = rU) :
    ∀ g ∈ s.upperApprovedGoodSet G hG v, 1 < p g := by
  have hH := s.upperBuyerFin_highPrice_gt_one G hG v ε hεhi x p hHZ
  have hM := s.upperBuyerFin_middlePrice_gt_one_of_floorRows
    G hG v ε rF hε hεhi x p hHZ hpriceF
  have hU := s.upperBuyerFin_upperReferencePrice_gt_one
    G hG v ε rU (by linarith) x p hHZ hpriceU
  intro g hg
  rcases Finset.mem_union.mp hg with hHM | hUmem
  · rcases Finset.mem_union.mp hHM with hHmem | hMmem
    · exact hH g hHmem
    · exact hM g hMmem
  · exact hU g hUmem

/-- The independent price floor closes the zero mass-dual step for any
common optimal dual of the actual upper-buyer rows. -/
theorem upperBuyerCommonDual_mu_zero_of_referenceFloors
    (hG : G.IsAdmissible) (v : Fin n)
    (ε rF rU β μ : ℝ) (hε : 0 ≤ ε) (hεhi : ε ≤ 1 / 100)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceF : ∀ g ∈ s.goodSetFin G hG
      (s.floorReferenceGoodSet G v), p g = rF)
    (hpriceU : ∀ g ∈ s.goodSetFin G hG
      (s.upperReferenceGoodSet G v), p g = rU)
    (hdual : ∀ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p β μ) :
    μ = 0 := by
  obtain ⟨i, hi⟩ : (s.buyerSetFin G
      (s.upperBuyerSet G v)).Nonempty := by
    apply Finset.card_pos.mp
    rw [s.buyerSetFin_card G, s.upperBuyerSet_card G v]
    have hC := s.upperBuyerPopulation_ge_thousand G hG v
    omega
  have hfloor := s.upperBuyerFin_approvedPrice_gt_one
    G hG v ε rF rU hε hεhi x p hHZ hpriceF hpriceU
  apply hzOptimalDual_mu_zero_of_strictApprovedFloor
    (s.marketValueFin G hG i) p β μ hHZ.2.1 ?_ (hdual i hi)
  intro g hvalue
  have hg : g ∈ s.upperApprovedGoodSet G hG v := by
    by_contra hnot
    exact hvalue (s.upperBuyerFin_zero_outsideApproved
      G hG v i g hi hnot)
  exact hfloor g hg


/-- The independent approved-price floor now supplies the zero-dual
premise of the staged Claim 1 near-full approved-spending lemma. The
remaining lower bound on `β` is stated explicitly; in the high-price
deficit branch it follows from the high option and its price cap. -/
theorem upperBuyerFin_approvedExpenditure_ge_nineTenths_of_referenceFloors
    (hG : G.IsAdmissible) (v : Fin n)
    (ε rF rU β μ : ℝ) (hε : 0 ≤ ε) (hεhi : ε ≤ 1 / 100)
    (hβ : 1 / 5 ≤ β)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceF : ∀ g ∈ s.goodSetFin G hG
      (s.floorReferenceGoodSet G v), p g = rF)
    (hpriceU : ∀ g ∈ s.goodSetFin G hG
      (s.upperReferenceGoodSet G v), p g = rU)
    (hdual : ∀ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p β μ) :
    ((s.upperBuyerSet G v).card : ℝ) * (9 / 10) ≤
      ∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
        ∑ g ∈ s.upperApprovedGoodSet G hG v, p g * x i g := by
  have hμ := s.upperBuyerCommonDual_mu_zero_of_referenceFloors
    G hG v ε rF rU β μ hε hεhi x p hHZ hpriceF hpriceU hdual
  exact s.upperBuyerFin_approvedExpenditure_ge_nineTenths
    G hG v ε hε (by linarith) x p hHZ β μ hdual hμ hβ

end ThresholdMarketScale
end FairDivision.FE.Hardness
