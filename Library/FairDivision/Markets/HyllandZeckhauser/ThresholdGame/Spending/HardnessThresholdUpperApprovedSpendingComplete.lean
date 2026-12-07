import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdUpperApprovedFloor

/-!
# Claim 1 upper-buyer spending from independent price bounds

The upper-reference approver bound caps its price below 5/2. Once the
independent approved-price floors force the common mass dual to zero,
the upper-reference good's value 1/2 forces the common budget-dual slope
above 1/5. This closes the final quantitative premise of the staged
nine-tenths approved-spending result.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The actual upper-reference approver population keeps its common price
below 5/2 at the Claim 1 accuracy scale. -/
theorem upperReferencePrice_le_fiveHalves
    (hG : G.IsAdmissible) (v : Fin n)
    (ε r : ℝ) (hε : 0 ≤ ε) (hεhi : ε ≤ 1 / 100)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hprice : ∀ g ∈ s.goodSetFin G hG
      (s.upperReferenceGoodSet G v), p g = r) :
    r ≤ 5 / 2 := by
  have hkNat : 0 < s.k :=
    lt_of_lt_of_le (by decide : 0 < 28032) s.k_lower
  have hk : (0 : ℚ) < s.k := by exact_mod_cast hkNat
  have hfrac : (0 : ℚ) ≤ 1 / (4 * (s.k : ℚ)) := by positivity
  have hUq : s.upperEndpoint ≤ 4 := by
    unfold upperEndpoint
    linarith
  have hU : (s.upperEndpoint : ℝ) ≤ 4 := by exact_mod_cast hUq
  have hηq := (s.floor_referenceTolerance_window).2
  have hη : (s.referenceTolerance : ℝ) ≤ 1 / 10 := by
    calc
      _ ≤ ((1 / 10 : ℚ) : ℝ) := Rat.cast_mono hηq
      _ = 1 / 10 := by norm_num
  have hsum : (s.upperEndpoint : ℝ) +
      (s.referenceTolerance : ℝ) ≤ 41 / 10 := by linarith
  have hmul : ((s.upperEndpoint : ℝ) +
      (s.referenceTolerance : ℝ)) * ε ≤ 41 / 1000 := by
    have hfirst : ((s.upperEndpoint : ℝ) +
        (s.referenceTolerance : ℝ)) * ε ≤ (41 / 10) * ε := by
      exact mul_le_mul_of_nonneg_right hsum hε
    nlinarith
  have hcap := s.upperReferencePrice_nominalUpper_of_uniform
    G hG v ε r hε x p hHZ hprice
  nlinarith [hcap, hsum, hmul]

/-- An upper buyer's valued upper-reference good forces a positive
budget-dual slope once the mass multiplier is zero. -/
theorem upperBuyerCommonDual_beta_ge_oneFifth
    (hG : G.IsAdmissible) (v : Fin n)
    (ε r β μ : ℝ) (hε : 0 ≤ ε) (hεhi : ε ≤ 1 / 100)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hprice : ∀ g ∈ s.goodSetFin G hG
      (s.upperReferenceGoodSet G v), p g = r)
    (hdual : ∀ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p β μ)
    (hμ : μ = 0) :
    1 / 5 ≤ β := by
  classical
  have hI : (s.buyerSetFin G (s.upperBuyerSet G v)).Nonempty := by
    apply Finset.card_pos.mp
    rw [s.buyerSetFin_card G, s.upperBuyerSet_card G v]
    have hC := s.upperBuyerPopulation_ge_thousand G hG v
    omega
  obtain ⟨i, hi⟩ := hI
  have hH : (s.goodSetFin G hG
      (s.upperReferenceGoodSet G v)).Nonempty := by
    apply Finset.card_pos.mp
    rw [s.goodSetFin_card G hG]
    exact Finset.card_pos.mpr (s.upperReferenceGoodSet_nonempty G v)
  obtain ⟨g, hg⟩ := hH
  have hu := s.upperBuyerFin_referenceValue G hG v i g hi hg
  have hβ0 := (hdual i hi).1
  have hfeasible := (hdual i hi).2.2.2.1 g
  rw [hu, hprice g hg, hμ] at hfeasible
  have hcap := s.upperReferencePrice_le_fiveHalves
    G hG v ε r hε hεhi x p hHZ hprice
  have hprod := mul_le_mul_of_nonneg_left hcap hβ0
  nlinarith

/-- The actual upper buyers spend at least nine tenths of their total
budgets on approved goods. No mass-dual or slope lower bound is assumed;
both follow from the independent price floors and the reference cap. -/
theorem upperBuyerFin_approvedExpenditure_ge_nineTenths_of_referenceBounds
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
    ((s.upperBuyerSet G v).card : ℝ) * (9 / 10) ≤
      ∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
        ∑ g ∈ s.upperApprovedGoodSet G hG v, p g * x i g := by
  have hμ := s.upperBuyerCommonDual_mu_zero_of_referenceFloors
    G hG v ε rF rU β μ hε hεhi x p hHZ hpriceF hpriceU hdual
  have hβ := s.upperBuyerCommonDual_beta_ge_oneFifth
    G hG v ε rU β μ hε hεhi x p hHZ hpriceU hdual hμ
  exact s.upperBuyerFin_approvedExpenditure_ge_nineTenths_of_referenceFloors
    G hG v ε rF rU β μ hε hεhi hβ x p hHZ hpriceF hpriceU hdual

end ThresholdMarketScale
end FairDivision.FE.Hardness
