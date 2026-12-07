import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoParameterWindow
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdFloorSharpLowLower
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimOne.HardnessThresholdClaimOneLowPriceCeiling

/-!
# Claim 1 low-price window at the paper's fixed accuracy scale

The quadratic source accuracy controls the actual floor-buyer population
error. The existing floor average and nominal reference estimates provide
the sharp lower side; the common floor dual and above-switch spending
argument provide the coarse upper side. A chosen floor buyer and a chosen
low/middle good merely witness the nonempty named role sets.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The paper's `ε≤eₐ/(12k)²`, after choosing `eₐ≤1`, makes the
actual floor-buyer population small enough for the low-price cap. -/
theorem floorBuyerFin_population_mul_error_le_oneSixHundredFortieth
    (hG : G.IsAdmissible) (v : Fin n)
    (e ε : ℝ) (he : e ≤ 1) (hε : 0 ≤ ε)
    (haccuracy : ε ≤ e / (12 * (s.k : ℝ)) ^ 2) :
    ((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ) * ε ≤
      1 / 640 := by
  have hdeg : (G.outNeighbors v).card ≤ 2 := (hG.2.2 v).2
  have hprod := Nat.mul_le_mul_left (56 * s.k) hdeg
  have hcard : (s.buyerSetFin G (s.floorBuyerSet G v)).card ≤
      112 * s.k := by
    rw [s.buyerSetFin_card G, s.floorBuyerSet_card G v]
    unfold floorBuyers
    omega
  have hcardR :
      ((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ) ≤
        112 * (s.k : ℝ) := by exact_mod_cast hcard
  have hmul := mul_le_mul_of_nonneg_right hcardR hε
  have hsmall := s.scale_mul_error_le_oneMillion_of_source_accuracy
    e ε he hε haccuracy
  refine hmul.trans ?_
  calc
    (112 * (s.k : ℝ)) * ε = 112 * ((s.k : ℝ) * ε) :=
      mul_assoc _ _ _
    _ ≤ 112 * (1 / 1000000) :=
      mul_le_mul_of_nonneg_left hsmall (by norm_num)
    _ ≤ 1 / 640 := by norm_num

/-- For an actual low good, the low-group price lies in both Claim 1
windows needed by the incoming-wire Claim 2 benchmark. -/
theorem floorBuyerFin_lowPrice_window_of_source_accuracy
    (hG : G.IsAdmissible) (v : Fin n)
    (i gL gM : Fin (s.marketSize G))
    (hi : i ∈ s.buyerSetFin G (s.floorBuyerSet G v))
    (hgL : gL ∈ s.goodSetFin G hG (s.lowGoodSet G v))
    (hgM : gM ∈ s.goodSetFin G hG (s.middleGoodSet G v))
    (e ε q rF : ℝ) (he : e ≤ 1) (hε : 0 ≤ ε)
    (haccuracy : ε ≤ e / (12 * (s.k : ℝ)) ^ 2)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceF : ∀ g ∈ s.goodSetFin G hG
      (s.floorReferenceGoodSet G v), p g = rF)
    (hpriceL : ∀ g ∈ s.goodSetFin G hG
      (s.lowGoodSet G v), p g = q) :
    1 - 3 / (16 * (s.k : ℝ)) - 59 * ε ≤ q ∧ q ≤ 11 / 10 := by
  have hkNat : 1 ≤ s.k :=
    (by decide : 1 ≤ 28032).trans s.k_lower
  have hk : (1 : ℝ) ≤ (s.k : ℝ) := by exact_mod_cast hkNat
  have hsmall := s.scale_mul_error_le_oneMillion_of_source_accuracy
    e ε he hε haccuracy
  have hεhi : ε ≤ 1 / 100 := by
    calc
      ε = 1 * ε := (one_mul ε).symm
      _ ≤ (s.k : ℝ) * ε := mul_le_mul_of_nonneg_right hk hε
      _ ≤ 1 / 1000000 := hsmall
      _ ≤ 1 / 100 := by norm_num
  have hlower := s.floorBuyerFin_lowPrice_ge_one_sub_delta_sub_59eps
    G hG v i gL gM hi hgL hgM ε rF hε hεhi x p hHZ hpriceF
  rw [hpriceL gL hgL] at hlower
  have hfloorSmall :=
    s.floorBuyerFin_population_mul_error_le_oneSixHundredFortieth
      G hG v e ε he hε haccuracy
  have hupper := s.floorBuyerFin_lowPrice_le_elevenTenths_of_HZ
    G hG v ε q rF hε hεhi hfloorSmall x p hHZ hpriceF hpriceL
  exact ⟨hlower, hupper⟩

end ThresholdMarketScale
end FairDivision.FE.Hardness
