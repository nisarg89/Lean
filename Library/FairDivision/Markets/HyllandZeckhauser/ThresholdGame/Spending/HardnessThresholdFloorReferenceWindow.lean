import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdFloorReferenceRevenue
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketScaleIdentities

/-!
# Explicit floor-reference price window

The nominal lower and upper reference-price inequalities are already proved
from the restricted-HZ market. This file converts their exact scale constants
to the numerical `19/10 ≤ r_F ≤ 21/10` window used by the floor-buyer
average-purchase argument. The error threshold `ε ≤ 1/100` is explicit.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

/-- The lower endpoint `4 - 3/(4k)` is between `3.9` and `4` at the
manuscript's concrete scale. -/
theorem floor_lowerEndpoint_window (s : ThresholdMarketScale) :
    (39 / 10 : ℚ) ≤ s.lowerEndpoint ∧ s.lowerEndpoint ≤ 4 := by
  have hkNat : 8 ≤ s.k := (by decide : 8 ≤ 28032).trans s.k_lower
  have hk : (8 : ℚ) ≤ (s.k : ℚ) := by exact_mod_cast hkNat
  have hk0 : (0 : ℚ) < (s.k : ℚ) := by linarith
  have hden : (0 : ℚ) < 4 * (s.k : ℚ) := by positivity
  have hfrac0 : (0 : ℚ) ≤ 3 / (4 * (s.k : ℚ)) := by positivity
  have hfrac : (3 : ℚ) / (4 * (s.k : ℚ)) ≤ 1 / 10 := by
    apply (div_le_iff₀ hden).2
    nlinarith
  unfold lowerEndpoint
  constructor <;> linarith

/-- The high-group tolerance is much smaller than the coarse `1/10`
allowance needed for the price window. -/
theorem floor_referenceTolerance_window (s : ThresholdMarketScale) :
    (0 : ℚ) ≤ s.referenceTolerance ∧ s.referenceTolerance ≤ 1 / 10 := by
  have hkNat : 1 ≤ s.k := (by decide : 1 ≤ 28032).trans s.k_lower
  have hk : (1 : ℚ) ≤ (s.k : ℚ) := by exact_mod_cast hkNat
  have hrNat : 1 ≤ s.r := s.r_positive
  have hr : (1 : ℚ) ≤ (s.r : ℚ) := by exact_mod_cast hrNat
  have hprod : (1 : ℚ) ≤ (s.k : ℚ) * (s.r : ℚ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hr)]
  have hden : (0 : ℚ) < 40000 * (s.k : ℚ) * (s.r : ℚ) := by positivity
  have hfrac0 : (0 : ℚ) ≤
      1 / (40000 * (s.k : ℚ) * (s.r : ℚ)) := by positivity
  have hfrac : (1 : ℚ) / (40000 * (s.k : ℚ) * (s.r : ℚ)) ≤ 1 / 10 := by
    apply (div_le_iff₀ hden).2
    nlinarith
  unfold referenceTolerance
  exact ⟨hfrac0, hfrac⟩

/-- Pure numerical conversion of the two nominal price inequalities. -/
theorem floor_reference_window_of_nominalBounds
    (L η ε r : ℝ)
    (hLlo : 39 / 10 ≤ L) (hLhi : L ≤ 4)
    (hηlo : 0 ≤ η) (hηhi : η ≤ 1 / 10)
    (hεlo : 0 ≤ ε) (hεhi : ε ≤ 1 / 100)
    (hlower : L / 2 ≤ r * (1 + (L / 2) * ε))
    (hupper : r ≤ (L + η) / 2 * (1 + ε)) :
    19 / 10 ≤ r ∧ r ≤ 21 / 10 := by
  have hL0 : 0 ≤ L := by linarith
  have hLε0 : 0 ≤ L * ε := mul_nonneg hL0 hεlo
  have hfactor0 : 0 ≤ 1 + (L / 2) * ε := by nlinarith
  have hr0 : 0 ≤ r := by
    by_contra hnot
    have hrlt : r < 0 := lt_of_not_ge hnot
    have hnonpos : r * (1 + (L / 2) * ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_lt hrlt) hfactor0
    linarith
  have hLε : L * ε ≤ 1 / 25 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (show 0 ≤ 4 - L by linarith)) hεlo]
  have hfactorHi : 1 + (L / 2) * ε ≤ 51 / 50 := by nlinarith
  have hprodLo := mul_le_mul_of_nonneg_left hfactorHi hr0
  have hsum : L + η ≤ 41 / 10 := by linarith
  have hprodHi₁ : (L + η) * (1 + ε) ≤ (41 / 10) * (1 + ε) :=
    mul_le_mul_of_nonneg_right hsum (by linarith)
  have hprodHi₂ : (41 / 10 : ℝ) * (1 + ε) ≤
      (41 / 10) * (101 / 100) :=
    mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
  constructor
  · nlinarith [hprodLo]
  · nlinarith [hprodHi₁, hprodHi₂]

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- At a restricted-HZ answer, a uniform floor-reference price lies in the
explicit window used by the subsequent floor-average estimates. -/
theorem floorReferencePrice_window_of_uniform
    (hG : G.IsAdmissible) (v : Fin n)
    (ε r : ℝ) (hεlo : 0 ≤ ε) (hεhi : ε ≤ 1 / 100)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hprice : ∀ g ∈ s.goodSetFin G hG
      (s.floorReferenceGoodSet G v), p g = r) :
    19 / 10 ≤ r ∧ r ≤ 21 / 10 := by
  have hLq := s.floor_lowerEndpoint_window
  have hηq := s.floor_referenceTolerance_window
  have hLlo : (39 / 10 : ℝ) ≤ (s.lowerEndpoint : ℝ) := by
    have hcast : ((39 / 10 : ℚ) : ℝ) ≤ (s.lowerEndpoint : ℝ) := by
      exact_mod_cast hLq.1
    convert hcast using 1 <;> norm_num
  have hLhi : (s.lowerEndpoint : ℝ) ≤ 4 := by
    exact_mod_cast hLq.2
  have hηlo : (0 : ℝ) ≤ (s.referenceTolerance : ℝ) := by
    exact_mod_cast hηq.1
  have hηhi : (s.referenceTolerance : ℝ) ≤ 1 / 10 := by
    have hcast : (s.referenceTolerance : ℝ) ≤ ((1 / 10 : ℚ) : ℝ) := by
      exact_mod_cast hηq.2
    convert hcast using 1 <;> norm_num
  have hεsmall : ε ≤ 1 / 12 := by linarith
  exact floor_reference_window_of_nominalBounds
    (s.lowerEndpoint : ℝ) (s.referenceTolerance : ℝ) ε r
    hLlo hLhi hηlo hηhi hεlo hεhi
    (s.floorReferencePrice_nominalLower_of_uniform
      G hG v ε r hεsmall x p hHZ hprice)
    (s.floorReferencePrice_nominalUpper_of_uniform
      G hG v ε r hεlo x p hHZ hprice)

/-- Equalizing utility-identical good groups gives the same window for the
reference price used by the named HZ decoder. -/
theorem floorReferenceGroup_minPrice_window
    (hG : G.IsAdmissible) (v : Fin n)
    (ε : ℝ) (hεlo : 0 ≤ ε) (hεhi : ε ≤ 1 / 100)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p) :
    ∃ r : ℝ,
      (∀ g ∈ s.goodSetFin G hG (s.floorReferenceGoodSet G v),
        hzGroupMinimumPrice (s.marketGoodGroupTag G hG) p g = r) ∧
      19 / 10 ≤ r ∧ r ≤ 21 / 10 := by
  let q := hzGroupMinimumPrice (s.marketGoodGroupTag G hG) p
  have hHZ' : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x q :=
    s.restrictedHZ_of_marketGroupMinimumPrice G hG ε x p hHZ
  obtain ⟨r, hprice⟩ := s.floorReferenceGroup_minPrice_uniform G hG v p
  exact ⟨r, hprice,
    s.floorReferencePrice_window_of_uniform G hG v ε r hεlo hεhi
      x q hHZ' hprice⟩

end ThresholdMarketScale
end FairDivision.FE.Hardness
