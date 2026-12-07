import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoHighPriceCeiling
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Switches.HardnessThresholdReferenceOrdering

/-!
# Manuscript accuracy parameter and the Claim 2 price window

The source paper permits decreasing its fixed positive rational accuracy
constant `eₐ`; choose it at most one. Its bound `ε ≤ eₐ/K²` with
`K = 12k` and this market's `k ≥ 28032` then implies the concrete
`k ε ≤ 1/10000` used to absorb the actual upper-buyer population error.
This is an arithmetic specialization of the paper's parameter choice, not
an additional market hypothesis. The upstream theorem establishing the
paper's `ε ≤ eₐ/K²` from the final reduction's inverse-size error remains
separate.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

/-- The fixed positive rational accuracy constant in the paper may be
shrunk to at most one before choosing the market's equilibrium error. -/
theorem exists_source_accuracy_constant_le_one
    (e₀ : ℚ) (he₀ : 0 < e₀) :
    ∃ e : ℚ, 0 < e ∧ e ≤ e₀ ∧ e ≤ 1 := by
  refine ⟨min e₀ 1, ?_, min_le_left _ _, min_le_right _ _⟩
  exact lt_min he₀ (by norm_num)

/-- `K=12k` and the paper's `ε≤eₐ/K²` imply the small population error
once the freely chosen fixed accuracy constant is also at most one. -/
theorem scale_mul_error_le_oneTenThousand_of_source_accuracy
    (s : ThresholdMarketScale) (e ε : ℝ)
    (he : e ≤ 1) (hε : 0 ≤ ε)
    (haccuracy : ε ≤ e / (12 * (s.k : ℝ)) ^ 2) :
    (s.k : ℝ) * ε ≤ 1 / 10000 := by
  have hkNat : 28032 ≤ s.k := s.k_lower
  have hk : (28032 : ℝ) ≤ (s.k : ℝ) := by exact_mod_cast hkNat
  have hk0 : (0 : ℝ) < (s.k : ℝ) := by linarith
  have hden : (0 : ℝ) < (12 * (s.k : ℝ)) ^ 2 := by positivity
  have hmul : ε * (12 * (s.k : ℝ)) ^ 2 ≤ e := by
    exact (le_div_iff₀ hden).mp haccuracy
  have hscaled : ((s.k : ℝ) * ε) * (144 * (s.k : ℝ)) ≤ e := by
    nlinarith [hmul]
  have hfactor : (10000 : ℝ) ≤ 144 * (s.k : ℝ) := by linarith
  have hnonneg : 0 ≤ (s.k : ℝ) * ε := mul_nonneg (le_of_lt hk0) hε
  have hcompare : ((s.k : ℝ) * ε) * 10000 ≤
      ((s.k : ℝ) * ε) * (144 * (s.k : ℝ)) := by
    exact mul_le_mul_of_nonneg_left hfactor hnonneg
  linarith

/-- The large concrete minimum scale gives a stronger convenient
population error budget used by the Claim 1 floor buyers. -/
theorem scale_mul_error_le_oneMillion_of_source_accuracy
    (s : ThresholdMarketScale) (e ε : ℝ)
    (he : e ≤ 1) (hε : 0 ≤ ε)
    (haccuracy : ε ≤ e / (12 * (s.k : ℝ)) ^ 2) :
    (s.k : ℝ) * ε ≤ 1 / 1000000 := by
  have hkNat : 28032 ≤ s.k := s.k_lower
  have hk : (28032 : ℝ) ≤ (s.k : ℝ) := by exact_mod_cast hkNat
  have hk0 : (0 : ℝ) < (s.k : ℝ) := by linarith
  have hden : (0 : ℝ) < (12 * (s.k : ℝ)) ^ 2 := by positivity
  have hmul : ε * (12 * (s.k : ℝ)) ^ 2 ≤ e :=
    (le_div_iff₀ hden).mp haccuracy
  have hscaled : ((s.k : ℝ) * ε) * (144 * (s.k : ℝ)) ≤ e := by
    nlinarith [hmul]
  have hfactor : (1000000 : ℝ) ≤ 144 * (s.k : ℝ) := by linarith
  have hnonneg : 0 ≤ (s.k : ℝ) * ε := mul_nonneg (le_of_lt hk0) hε
  have hcompare : ((s.k : ℝ) * ε) * 1000000 ≤
      ((s.k : ℝ) * ε) * (144 * (s.k : ℝ)) := by
    exact mul_le_mul_of_nonneg_left hfactor hnonneg
  linarith

/-- The same quadratic source accuracy resolves the floor versus
upper-reference price ordering used in Claim 1. -/
theorem floorReferencePrice_lt_upperReferencePrice_of_source_accuracy
    {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)
    (hG : G.IsAdmissible) (v : Fin n)
    (e ε rF rU : ℝ) (he : e ≤ 1) (hε : 0 ≤ ε)
    (haccuracy : ε ≤ e / (12 * (s.k : ℝ)) ^ 2)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hfloorPrice : ∀ g ∈ s.goodSetFin G hG
      (s.floorReferenceGoodSet G v), p g = rF)
    (hupperPrice : ∀ g ∈ s.goodSetFin G hG
      (s.upperReferenceGoodSet G v), p g = rU) :
    rF < rU := by
  have hk : (0 : ℝ) < (s.k : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 28032) s.k_lower)
  have hden : (0 : ℝ) < (12 * (s.k : ℝ)) ^ 2 := by positivity
  have hmul : ε * (12 * (s.k : ℝ)) ^ 2 ≤ e :=
    (le_div_iff₀ hden).mp haccuracy
  have hεsq : ε ≤ 1 / ((s.k : ℝ) * (s.k : ℝ)) := by
    apply (le_div_iff₀ (by positivity :
      0 < (s.k : ℝ) * (s.k : ℝ))).mpr
    nlinarith [hmul, mul_nonneg hε (sq_nonneg (s.k : ℝ))]
  exact s.floorReferencePrice_lt_upperReferencePrice
    G hG v ε rF rU hε (s.inverseSquareError_le_referenceGap ε hεsq)
    x p hHZ hfloorPrice hupperPrice

/-- The named incoming-wire market has the `P≤21/5` window required by
the upper-buyer middle-payment cap when the paper's quadratic accuracy
bound is instantiated with a fixed `eₐ≤1`. The upstream Claim 1 price
windows and local restricted-HZ hypotheses are retained verbatim. -/
theorem upperBuyerFin_highPrice_le_twentyOneFifths_of_source_accuracy
    {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)
    (hG : G.IsAdmissible) (v : Fin n)
    (e ε P rF rU δ : ℝ) (q : Fin n → ℝ)
    (he : e ≤ 1) (hε : 0 ≤ ε)
    (haccuracy : ε ≤ e / (12 * (s.k : ℝ)) ^ 2)
    (hP : 7 / 2 ≤ P)
    (hδ : δ = 3 / (16 * (s.k : ℝ)))
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceH : ∀ g ∈ s.goodSetFin G hG
      (s.highGoodSet G v), p g = P)
    (hpriceF : ∀ g ∈ s.goodSetFin G hG
      (s.floorReferenceGoodSet G v), p g = rF)
    (hpriceU : ∀ g ∈ s.goodSetFin G hG
      (s.upperReferenceGoodSet G v), p g = rU)
    (hpriceL : ∀ u ∈ G.inNeighbors v,
      ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G u), p g = q u)
    (hqhi : ∀ u ∈ G.inNeighbors v, q u ≤ 11 / 10)
    (hqlower : ∀ u ∈ G.inNeighbors v,
      1 - δ - 59 * ε ≤ q u) :
    P ≤ 21 / 5 := by
  have hsmall := scale_mul_error_le_oneTenThousand_of_source_accuracy
    s e ε he hε haccuracy
  have hkNat : 1 ≤ s.k :=
    (by decide : 1 ≤ 28032).trans s.k_lower
  have hk : (1 : ℝ) ≤ (s.k : ℝ) := by exact_mod_cast hkNat
  have hεhi : ε ≤ 1 / 100 := by nlinarith [hsmall]
  exact s.upperBuyerFin_highPrice_le_twentyOneFifths_of_incomingWires
    G hG v ε P rF rU δ q hε hεhi hP hδ hsmall x p hHZ
    hpriceH hpriceF hpriceU hpriceL hqhi hqlower

end ThresholdMarketScale
end FairDivision.FE.Hardness
