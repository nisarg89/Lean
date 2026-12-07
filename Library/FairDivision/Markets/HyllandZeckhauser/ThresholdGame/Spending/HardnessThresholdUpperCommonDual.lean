import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketSetTransport
import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZCommonDemandDual
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketZeroGood
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketRoleUtility
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessRestrictedHZZeroGood
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketRoleSets
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdUpperReferenceApprovers

/-!
# Attained common demand dual for a named upper-buyer population

All upper buyers at a threshold vertex have the same Table 2 utility row.
The globally zero-valued balancing good has zero price in a restricted HZ
answer, so the compiled finite demand LP provides one common attained dual.
The elementary upper-buyer population count only establishes nonemptiness;
no Claim 1 high-price crowding comparison is used.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- One budget and mass multiplier pair serves all actual upper buyers
at vertex `v`, with no price-floor or crowding premise. -/
theorem exists_upperBuyerFin_commonDemandDual
    (hG : G.IsAdmissible) (v : Fin n)
    (ε : ℝ)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p) :
    ∃ β μ : ℝ,
      ∀ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
        IsHZDemandDualOptimal (s.marketValueFin G hG i) p β μ := by
  classical
  let I := s.buyerSetFin G (s.upperBuyerSet G v)
  have hI : I.Nonempty := by
    apply Finset.card_pos.mp
    dsimp [I]
    rw [s.buyerSetFin_card G, s.upperBuyerSet_card G v]
    have ho : 1 ≤ (G.outNeighbors v).card := (hG.2.2 v).1
    have hko : s.k ≤ s.k * (G.outNeighbors v).card := by
      simpa using Nat.mul_le_mul_left s.k ho
    have hko' : 28032 ≤ s.k * (G.outNeighbors v).card :=
      s.k_lower.trans hko
    unfold upperBuyers
    rw [mul_assoc]
    omega
  obtain ⟨g₀, hzero⟩ := s.exists_marketValueFin_zero_good G hG
  have hp₀ : p g₀ = 0 := restrictedHZ_zeroColumn_price_zero ε
    (s.marketValueFin G hG) x p hHZ g₀ hzero
  have hrows : ∀ i ∈ I, ∀ j ∈ I,
      s.marketValueFin G hG i = s.marketValueFin G hG j := by
    intro i hi j hj
    have hiRole : s.buyerRole G ((s.buyerEquivFin G).symm i) =
        .upper v :=
      (s.mem_upperBuyerSet_iff_buyerRole G v
        ((s.buyerEquivFin G).symm i)).mp
        ((s.mem_buyerSetFin_iff G (s.upperBuyerSet G v) i).mp hi)
    have hjRole : s.buyerRole G ((s.buyerEquivFin G).symm j) =
        .upper v :=
      (s.mem_upperBuyerSet_iff_buyerRole G v
        ((s.buyerEquivFin G).symm j)).mp
        ((s.mem_buyerSetFin_iff G (s.upperBuyerSet G v) j).mp hj)
    funext g
    have h := s.marketUtility_eq_of_buyerRole_eq G
      ((s.buyerEquivFin G).symm i)
      ((s.buyerEquivFin G).symm j)
      ((s.goodEquivFin G hG).symm g)
      (hiRole.trans hjRole.symm)
    exact congrArg (fun q : ℚ => (q : ℝ)) h
  exact exists_hzCommonDemandDual_of_identicalRows
    (s.marketValueFin G hG) p I hI
    (fun i hi g => (s.marketValueFin_unit_interval G hG i g).2)
    hrows g₀ hp₀ (fun i hi => hzero i)

end ThresholdMarketScale
end FairDivision.FE.Hardness
