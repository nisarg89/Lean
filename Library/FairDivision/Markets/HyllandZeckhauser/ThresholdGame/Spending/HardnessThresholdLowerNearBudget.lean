import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZAnyDualBudget
import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZDemandAttainment
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdLowerTargetBudget
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoMiddleClearing
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketZeroGood
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessRestrictedHZZeroGood

/-!
# Near-budget lower-link payment in the actual threshold market

In the Claim 1/2 price window, a lower-link buyer's value is at most two
thirds of her expenditure.  An optimal HZ demand dual therefore has a
budget multiplier at least one sixth, even if its mass multiplier is
positive.  Approximate best response then makes the actual lower-link
payment at least `b_v (1-6ε)`.  All stated price floors and the middle
price ceiling remain explicit upstream market premises.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The square-market utility row of every named lower-link buyer is
supported exactly on her vertex's low and middle groups. -/
theorem lowerBuyerFin_value_eq_twoGroups
    (hG : G.IsAdmissible) (v : Fin n)
    (i g : Fin (s.marketSize G))
    (hi : i ∈ s.buyerSetFin G (s.lowerBuyerSet G v)) :
    s.marketValueFin G hG i g =
      if g ∈ s.goodSetFin G hG (s.lowGoodSet G v) then 1 / 2
      else if g ∈ s.goodSetFin G hG (s.middleGoodSet G v) then 1
      else 0 := by
  classical
  let b := (s.buyerEquivFin G).symm i
  let t := (s.goodEquivFin G hG).symm g
  have hb : s.buyerRole G b = .lower v :=
    (s.mem_lowerBuyerSet_iff_buyerRole G v b).mp
      ((s.mem_buyerSetFin_iff G (s.lowerBuyerSet G v) i).mp hi)
  have hL : g ∈ s.goodSetFin G hG (s.lowGoodSet G v) ↔
      s.goodRole G t = .low v :=
    (s.mem_goodSetFin_iff G hG (s.lowGoodSet G v) g).trans
      (s.mem_lowGoodSet_iff_goodRole G v t)
  have hM : g ∈ s.goodSetFin G hG (s.middleGoodSet G v) ↔
      s.goodRole G t = .middle v :=
    (s.mem_goodSetFin_iff G hG (s.middleGoodSet G v) g).trans
      (s.mem_middleGoodSet_iff_goodRole G v t)
  change ((s.marketUtility G b t : ℚ) : ℝ) = _
  rw [show s.marketUtility G b t =
    (if s.goodRole G t = .low v then 1 / 2
      else if s.goodRole G t = .middle v then 1 else 0) by
        simp [marketUtility, hb]]
  by_cases hgL : g ∈ s.goodSetFin G hG (s.lowGoodSet G v)
  · simp [hgL, (hL.mp hgL)]
  · have htL : s.goodRole G t ≠ .low v := fun h => hgL (hL.mpr h)
    by_cases hgM : g ∈ s.goodSetFin G hG (s.middleGoodSet G v)
    · simp [hgL, hgM, htL, (hM.mp hgM)]
    · have htM : s.goodRole G t ≠ .middle v := fun h => hgM (hM.mpr h)
      simp [hgL, hgM, htL, htM]

/-- Literal lower-link rows obey the pointwise `2/3` value-per-price
ceiling whenever low goods cost at least `3/4` and middle goods at least
`3/2`. -/
theorem lowerBuyerFin_value_le_twoThirds_price
    (hG : G.IsAdmissible) (v : Fin n)
    (i : Fin (s.marketSize G))
    (hi : i ∈ s.buyerSetFin G (s.lowerBuyerSet G v))
    (p : Fin (s.marketSize G) → ℝ) (hp : ∀ g, 0 ≤ p g)
    (hLprice : ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G v),
      3 / 4 ≤ p g)
    (hMprice : ∀ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
      3 / 2 ≤ p g) :
    ∀ g, s.marketValueFin G hG i g ≤ (2 / 3) * p g := by
  intro g
  rw [s.lowerBuyerFin_value_eq_twoGroups G hG v i g hi]
  by_cases hgL : g ∈ s.goodSetFin G hG (s.lowGoodSet G v)
  · simp only [if_pos hgL]
    nlinarith [hLprice g hgL]
  · simp only [if_neg hgL]
    by_cases hgM : g ∈ s.goodSetFin G hG (s.middleGoodSet G v)
    · simp only [if_pos hgM]
      nlinarith [hMprice g hgM]
    · simp only [if_neg hgM]
      nlinarith [hp g]

/-- Each named lower-link buyer nearly spends her whole budget on her
approved low and middle groups.  The demand dual is obtained from the
existing free balancing good and finite LP duality. -/
theorem lowerBuyerFin_targetPayment_ge_one_sub_sixError
    (hG : G.IsAdmissible) (v : Fin n)
    (ε : ℝ) (hε : 0 ≤ ε)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hLprice : ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G v),
      3 / 4 ≤ p g)
    (hMprice : ∀ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
      3 / 2 ≤ p g)
    (gM : Fin (s.marketSize G))
    (hgM : gM ∈ s.goodSetFin G hG (s.middleGoodSet G v))
    (hMcap : p gM ≤ 3)
    (i : Fin (s.marketSize G))
    (hi : i ∈ s.buyerSetFin G (s.lowerBuyerSet G v)) :
    1 - 6 * ε ≤
      ∑ g ∈ s.goodSetFin G hG (s.lowGoodSet G v) ∪
          s.goodSetFin G hG (s.middleGoodSet G v), p g * x i g := by
  classical
  let U := s.marketValueFin G hG
  let L := s.goodSetFin G hG (s.lowGoodSet G v)
  let M := s.goodSetFin G hG (s.middleGoodSet G v)
  obtain ⟨g₀, hzero⟩ := s.exists_marketValueFin_zero_good G hG
  have hp₀ : p g₀ = 0 :=
    restrictedHZ_zeroColumn_price_zero ε U x p hHZ g₀ hzero
  have hvalueOne : ∀ g, U i g ≤ 1 := by
    intro g
    change s.marketValueFin G hG i g ≤ 1
    rcases s.marketValueFin_threeValues G hG i g with h | h | h <;>
      rw [h] <;> norm_num
  obtain ⟨β, μ, hdual⟩ :=
    exists_hzDemandDual (U i) p g₀ hvalueOne hp₀ (hzero i)
  have hcap := s.lowerBuyerFin_value_le_twoThirds_price G hG v
    i hi p hHZ.2.1 hLprice hMprice
  have hunit : U i gM = 1 := by
    change s.marketValueFin G hG i gM = 1
    rw [s.lowerBuyerFin_value_eq_twoGroups G hG v i gM hi]
    have hgL : gM ∉ L := by
      intro h
      exact (Finset.disjoint_left.mp
        (s.lowGoodSetFin_disjoint_middleGoodSetFin G hG v)) h hgM
    simp [L, M, hgL, hgM]
  have hβ : 1 / 6 ≤ β :=
    hzBudgetMultiplier_ge_oneSixth_of_valueCap (U i) p β μ
      hdual hcap gM hunit hMcap
  have hspend : 1 - 6 * ε ≤ matchingSpending p x i :=
    hzBuyer_spending_ge_one_sub_sixError_anyDual
      ε hε U x p hHZ i β μ hdual hβ
  have hzeroOutside : ∀ g ∉ L ∪ M, U i g = 0 := by
    intro g hg
    have hgL : g ∉ L := fun h => hg (Finset.mem_union.mpr (Or.inl h))
    have hgM : g ∉ M := fun h => hg (Finset.mem_union.mpr (Or.inr h))
    change s.marketValueFin G hG i g = 0
    rw [s.lowerBuyerFin_value_eq_twoGroups G hG v i g hi]
    simp [L, M, hgL, hgM]
  rw [← hzApprovedExpenditure_eq_spending ε U x p hHZ i
    (L ∪ M) hzeroOutside] at hspend
  exact hspend

/-- Summing the preceding row bound supplies the lower side of the
Claim-3 lower-link target-account error. -/
theorem targetLowerPaymentFin_ge_nearBudgets
    (hG : G.IsAdmissible) (v : Fin n)
    (ε : ℝ) (hε : 0 ≤ ε)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hLprice : ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G v),
      3 / 4 ≤ p g)
    (hMprice : ∀ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
      3 / 2 ≤ p g)
    (gM : Fin (s.marketSize G))
    (hgM : gM ∈ s.goodSetFin G hG (s.middleGoodSet G v))
    (hMcap : p gM ≤ 3) :
    ((s.targetRolePayersFin G (fun r => r = .lower v)).card : ℝ) *
      (1 - 6 * ε) ≤ s.targetLowerPaymentFin G hG v x p := by
  classical
  let I := s.buyerSetFin G (s.lowerBuyerSet G v)
  let L := s.goodSetFin G hG (s.lowGoodSet G v)
  let M := s.goodSetFin G hG (s.middleGoodSet G v)
  have hdisj : Disjoint L M :=
    s.lowGoodSetFin_disjoint_middleGoodSetFin G hG v
  have hsum : (I.card : ℝ) * (1 - 6 * ε) ≤
      ∑ i ∈ I, ∑ g ∈ L ∪ M, p g * x i g := by
    calc
      (I.card : ℝ) * (1 - 6 * ε) =
          ∑ _i ∈ I, (1 - 6 * ε) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ I, ∑ g ∈ L ∪ M, p g * x i g := by
        apply Finset.sum_le_sum
        intro i hi
        exact s.lowerBuyerFin_targetPayment_ge_one_sub_sixError
          G hG v ε hε x p hHZ hLprice hMprice
          gM hgM hMcap i hi
  simp_rw [Finset.sum_union hdisj] at hsum
  simp only [I, ← s.middleTargetLowerPayers_eq_named G v] at hsum
  simpa only [targetLowerPaymentFin, targetPaymentFin,
    Finset.sum_add_distrib, I, L, M] using hsum


/-- The two budget sides combine into the exact lower-link account error
used by Claim 3: `6 b_v ε`, with the named population cardinality as
`b_v`. -/
theorem targetLowerPaymentFin_abs_budgetError
    (hG : G.IsAdmissible) (v : Fin n)
    (ε : ℝ) (hε : 0 ≤ ε)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hLprice : ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G v),
      3 / 4 ≤ p g)
    (hMprice : ∀ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
      3 / 2 ≤ p g)
    (gM : Fin (s.marketSize G))
    (hgM : gM ∈ s.goodSetFin G hG (s.middleGoodSet G v))
    (hMcap : p gM ≤ 3) :
    |s.targetLowerPaymentFin G hG v x p -
      ((s.targetRolePayersFin G (fun r => r = .lower v)).card : ℝ)| ≤
      6 * ((s.targetRolePayersFin G
        (fun r => r = .lower v)).card : ℝ) * ε := by
  let b : ℝ :=
    ((s.targetRolePayersFin G (fun r => r = .lower v)).card : ℝ)
  have hb0 : 0 ≤ b := by
    dsimp only [b]
    exact Nat.cast_nonneg _
  have hlo := s.targetLowerPaymentFin_ge_nearBudgets
    G hG v ε hε x p hHZ hLprice hMprice gM hgM hMcap
  have hhi := s.targetLowerPaymentFin_le_budgets
    G hG v ε x p hHZ
  change |s.targetLowerPaymentFin G hG v x p - b| ≤ 6 * b * ε
  change b * (1 - 6 * ε) ≤ s.targetLowerPaymentFin G hG v x p at hlo
  change s.targetLowerPaymentFin G hG v x p ≤ b * (1 + ε) at hhi
  apply abs_le.mpr
  constructor <;> nlinarith [mul_nonneg hb0 hε]

end ThresholdMarketScale
end FairDivision.FE.Hardness
