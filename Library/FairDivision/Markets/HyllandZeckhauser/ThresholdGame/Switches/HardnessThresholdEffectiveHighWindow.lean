import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimOne.HardnessThresholdClaimOneHighFloorComplete
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoHighPriceCap

/-!
# Effective high-price window after Claims 1 and 2

The Claim 3 window must include both the reference tolerance and the
approximate-equilibrium price error. Claim 1 supplies a lower high-price
bound through the floor reference price; Claim 2 supplies an upper bound
through positive upper-buyer high payment. This arithmetic bridge records
the common effective tolerance η_eff = η_ref + 677 k ε.

Its inputs are the exact market inequalities, rather than a silent
replacement of η_eff by η_ref.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

/-- Common symmetric high-price envelope from the two asymmetric market
estimates. The factor 677 absorbs 5ε and 84·(8kε) on the upper side,
and 9ε plus 64kε on the lower side. -/
theorem effectiveHighWindow_of_claimOneTwo
    (k C L U η ε rF P : ℝ)
    (hk : 1 ≤ k) (hε : 0 ≤ ε)
    (hLlo : 39 / 10 ≤ L) (hLhi : L ≤ 4)
    (hUhi : U ≤ 4) (hη : 0 ≤ η) (hηhi : η ≤ 1 / 10)
    (hrFhi : rF ≤ 21 / 10)
    (hC : C ≤ 8 * k)
    (hreference : L / 2 ≤ rF * (1 + (L / 2) * ε))
    (hlower : 2 * rF - 64 * k * ε ≤ P)
    (hupper : P ≤ U + η + (U + η) * ε + 84 * C * ε) :
    L - (η + 677 * k * ε) ≤ P ∧
      P ≤ U + (η + 677 * k * ε) := by
  have hLε : L * ε ≤ 4 * ε := by
    have h := mul_le_mul_of_nonneg_right hLhi hε
    linarith
  have hLε0 : 0 ≤ L * ε := by
    have hL0 : 0 ≤ L := by linarith
    exact mul_nonneg hL0 hε
  have hLtoR : L ≤ 2 * rF + 9 * ε := by
    have hprod := mul_le_mul_of_nonneg_left hLε (by norm_num : (0 : ℝ) ≤ 21 / 10)
    have hrFprod := mul_le_mul_of_nonneg_right hrFhi hLε0
    nlinarith [hreference, hprod, hrFprod]
  have hlowerEff : L - (η + 677 * k * ε) ≤ P := by
    have hdiff : 64 * k + 9 ≤ 677 * k := by linarith
    have hmul := mul_le_mul_of_nonneg_right hdiff hε
    linarith
  have hsum : U + η ≤ 41 / 10 := by linarith
  have hUε : (U + η) * ε ≤ 5 * ε := by
    have h := mul_le_mul_of_nonneg_right hsum hε
    nlinarith
  have hCε : C * ε ≤ 8 * k * ε :=
    mul_le_mul_of_nonneg_right hC hε
  have hupperEff : P ≤ U + (η + 677 * k * ε) := by
    have hfive : 5 * ε ≤ 5 * k * ε := by
      have h := mul_nonneg (sub_nonneg.mpr hk) hε
      nlinarith
    nlinarith [hupper, hUε, hCε, hfive]
  exact ⟨hlowerEff, hupperEff⟩

end ThresholdMarketScale
end FairDivision.FE.Hardness
