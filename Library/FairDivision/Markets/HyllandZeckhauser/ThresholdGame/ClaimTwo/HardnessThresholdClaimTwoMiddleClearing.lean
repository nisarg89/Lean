import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdLowMiddleTargetRevenue
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdLowApprovers
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdUpperReferenceApprovers
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketGroupPrice

/-!
# Claim 2 middle-target clearing in the named threshold market

For a fixed vertex, restricted HZ and the market's tagged valuation table
identify the only three populations that can pay for its middle goods.
After group-minimum price normalization, their payments sum to exactly
the middle price times the concrete middle-good supply.  This discharges
the revenue-identity premise of the manuscript's reverse middle-price
comparison.  Bounds on the three population payments and the lower price
window are separate Claim 1/2 obligations.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The role-filtered lower payers are the market's named lower-link rows. -/
theorem middleTargetLowerPayers_eq_named (v : Fin n) :
    s.targetRolePayersFin G (fun r => r = .lower v) =
      s.buyerSetFin G (s.lowerBuyerSet G v) := by
  classical
  ext i
  simp only [targetRolePayersFin, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact ((s.mem_buyerSetFin_iff G (s.lowerBuyerSet G v) i).trans
    (s.mem_lowerBuyerSet_iff_buyerRole G v _)).symm

/-- The role-filtered upper payers are the named upper-buyer rows. -/
theorem middleTargetUpperPayers_eq_named (v : Fin n) :
    s.targetRolePayersFin G (fun r => r = .upper v) =
      s.buyerSetFin G (s.upperBuyerSet G v) := by
  classical
  ext i
  simp only [targetRolePayersFin, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact ((s.mem_buyerSetFin_iff G (s.upperBuyerSet G v) i).trans
    (s.mem_upperBuyerSet_iff_buyerRole G v _)).symm

/-- The role-filtered floor payers are the named floor-buyer rows. -/
theorem middleTargetFloorPayers_eq_named (v : Fin n) :
    s.targetRolePayersFin G (fun r => r = .floor v) =
      s.buyerSetFin G (s.floorBuyerSet G v) := by
  classical
  ext i
  simp only [targetRolePayersFin, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact ((s.mem_buyerSetFin_iff G (s.floorBuyerSet G v) i).trans
    (s.mem_floorBuyerSet_iff_buyerRole G v _)).symm

/-- Exact middle-good revenue from the three named populations.  Uniform
price is the output of group-minimum normalization, not a consequence of
an arbitrary restricted-HZ price vector. -/
theorem middleTarget_revenue_eq_namedPayments
    (hG : G.IsAdmissible) (v : Fin n)
    (ε m : ℝ)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceM : ∀ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
      p g = m) :
    m * (s.middleGoods (G.outNeighbors v).card : ℝ) =
      (∑ i ∈ s.buyerSetFin G (s.lowerBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v), p g * x i g) +
      (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v), p g * x i g) +
      (∑ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v), p g * x i g) := by
  classical
  let M := s.goodSetFin G hG (s.middleGoodSet G v)
  have hcard : M.card = s.middleGoods (G.outNeighbors v).card := by
    dsimp [M]
    rw [s.goodSetFin_card G hG, s.middleGoodSet_card G v]
  have hsum : (∑ g ∈ M, p g) = (M.card : ℝ) * m := by
    calc
      (∑ g ∈ M, p g) = ∑ _g ∈ M, m := by
        apply Finset.sum_congr rfl
        intro g hg
        exact hpriceM g hg
      _ = (M.card : ℝ) * m := by simp
  have hrole := s.middleTarget_revenue_eq_rolePayments G hG v ε x p hHZ
  rw [s.middleTargetLowerPayers_eq_named G v,
    s.middleTargetUpperPayers_eq_named G v,
    s.middleTargetFloorPayers_eq_named G v] at hrole
  calc
    m * (s.middleGoods (G.outNeighbors v).card : ℝ) =
        ∑ g ∈ M, p g := by rw [hsum, hcard]; ring
    _ = _ := by simpa only [M] using hrole


/-- Group-minimum normalization supplies a single middle price at every
vertex.  This uses the nonempty middle supply and role-tag equality; it
does not require an additional price-symmetry assumption on the original
restricted-HZ instance. -/
theorem middleTarget_uniform_groupMinimumPrice
    (hG : G.IsAdmissible) (v : Fin n)
    (p : Fin (s.marketSize G) → ℝ) :
    ∃ m : ℝ,
      ∀ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
        hzGroupMinimumPrice (s.marketGoodGroupTag G hG) p g = m := by
  classical
  let M := s.goodSetFin G hG (s.middleGoodSet G v)
  have hM : M.Nonempty := by
    apply Finset.card_pos.mp
    rw [s.goodSetFin_card G hG, s.middleGoodSet_card G v]
    have ho : 1 ≤ (G.outNeighbors v).card := (hG.2.2 v).1
    have hko : 28032 ≤ s.k * (G.outNeighbors v).card := by
      apply s.k_lower.trans
      simpa using Nat.mul_le_mul_left s.k ho
    have htwice : 2 * s.k * (G.outNeighbors v).card =
        2 * (s.k * (G.outNeighbors v).card) := by ring
    unfold middleGoods
    omega
  obtain ⟨g₀, hg₀⟩ := hM
  have htag (g : Fin (s.marketSize G)) (hg : g ∈ M) :
      s.marketGoodGroupTag G hG g = .middle v := by
    have hg' := (s.mem_goodSetFin_iff G hG (s.middleGoodSet G v) g).mp
      (by simpa only [M] using hg)
    exact (s.mem_middleGoodSet_iff_goodRole G v _).mp hg'
  refine ⟨hzGroupMinimumPrice (s.marketGoodGroupTag G hG) p g₀, ?_⟩
  intro g hg
  apply hzGroupMinimumPrice_eq_of_tag
  calc
    s.marketGoodGroupTag G hG g = .middle v := htag g hg
    _ = s.marketGoodGroupTag G hG g₀ := (htag g₀ hg₀).symm

/-- The manuscript's middle-target clearing identity after the already
proved group-minimum price reduction.  The remaining Claim 2 work is to
bound these three actual payment sums under the price-gap hypothesis. -/
theorem middleTarget_revenue_eq_namedPayments_groupMinimum
    (hG : G.IsAdmissible) (v : Fin n)
    (ε : ℝ)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p) :
    ∃ m : ℝ,
      m * (s.middleGoods (G.outNeighbors v).card : ℝ) =
        (∑ i ∈ s.buyerSetFin G (s.lowerBuyerSet G v),
          ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
            hzGroupMinimumPrice (s.marketGoodGroupTag G hG) p g * x i g) +
        (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
          ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
            hzGroupMinimumPrice (s.marketGoodGroupTag G hG) p g * x i g) +
        (∑ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
          ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
            hzGroupMinimumPrice (s.marketGoodGroupTag G hG) p g * x i g) := by
  obtain ⟨m, hm⟩ := s.middleTarget_uniform_groupMinimumPrice G hG v p
  refine ⟨m, ?_⟩
  exact s.middleTarget_revenue_eq_namedPayments G hG v ε m x
    (hzGroupMinimumPrice (s.marketGoodGroupTag G hG) p)
    (s.restrictedHZ_of_marketGroupMinimumPrice G hG ε x p hHZ) hm

end ThresholdMarketScale
end FairDivision.FE.Hardness
