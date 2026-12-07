import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimThree.HardnessThresholdClaimThreeNumericalHierarchy

/-!
# Claim 3 numerical estimates at a concrete accuracy choice

The manuscript permits the approximation constant to be reduced.  For
`e ≤ 10⁻¹²` and reference multiplier `r ≥ 1000`, the exact market
accuracy inequality `ε ≤ e/(12k)²` supplies both scaled errors used by
the all-vertex threshold decoder.  This module leaves the sharp Claim 2
price comparisons and group-price normalization visible.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

/-- At `r ≥ 1000`, the reference tolerance contributes at most
`1/40000000` after multiplication by the arithmetic scale. -/
theorem claimThree_scaledReferenceTolerance_le
    (s : ThresholdMarketScale) (hr : 1000 ≤ s.r) :
    (s.k : ℝ) * (s.referenceTolerance : ℝ) ≤
      1 / 40000000 := by
  have hkq : (0 : ℚ) < (s.k : ℚ) := by
    exact_mod_cast (lt_of_lt_of_le
      (by decide : 0 < 28032) s.k_lower)
  have hrq : (0 : ℚ) < (s.r : ℚ) := by
    exact_mod_cast s.r_positive
  have hrqMin : (1000 : ℚ) ≤ (s.r : ℚ) := by
    exact_mod_cast hr
  have hcancel : (s.k : ℚ) * s.referenceTolerance =
      1 / (40000 * (s.r : ℚ)) := by
    unfold referenceTolerance
    field_simp [ne_of_gt hkq, ne_of_gt hrq] <;> ring
  have hq : (s.k : ℚ) * s.referenceTolerance ≤
      1 / 40000000 := by
    rw [hcancel]
    apply (div_le_iff₀ (by positivity :
      (0 : ℚ) < 40000 * (s.r : ℚ))).mpr
    nlinarith [hrqMin]
  have hReal : (((s.k : ℚ) * s.referenceTolerance : ℚ) : ℝ) ≤
      ((1 / 40000000 : ℚ) : ℝ) := by exact_mod_cast hq
  push_cast at hReal
  exact hReal

/-- The source accuracy and concrete small constant provide both
scaled bounds needed by the decoder's three error budgets. -/
theorem claimThree_scaledErrors_of_sourceAccuracy
    (s : ThresholdMarketScale) (hr : 1000 ≤ s.r)
    (e ε : ℝ) (he : e ≤ 1 / 1000000000000)
    (hε : 0 ≤ ε)
    (haccuracy : ε ≤ e / (12 * (s.k : ℝ)) ^ 2) :
    (s.k : ℝ) ^ 2 * ε ≤ 1 / 10000000000 ∧
    (s.k : ℝ) * s.claimThreeComparisonTolerance ε ≤
      1 / 1000000 := by
  have hk : (0 : ℝ) < (s.k : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le
      (by decide : 0 < 28032) s.k_lower)
  have hden : (0 : ℝ) < (12 * (s.k : ℝ)) ^ 2 := by
    positivity
  have hεden : ε * (12 * (s.k : ℝ)) ^ 2 ≤ e :=
    (le_div_iff₀ hden).mp haccuracy
  have hτ := s.claimThree_scaledReferenceTolerance_le hr
  constructor
  · nlinarith [hεden, he]
  · unfold claimThreeComparisonTolerance
    nlinarith [hτ, hεden, he]

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The exact three Claim 3 decoder inequalities, now obtained from
market admissibility and the selected accuracy parameters alone. -/
theorem claimThree_numericalHierarchy_of_sourceAccuracy
    (hG : G.IsAdmissible) (hr : 1000 ≤ s.r)
    (v : Fin n) (e ε : ℝ)
    (he : e ≤ 1 / 1000000000000) (hε : 0 ≤ ε)
    (haccuracy : ε ≤ e / (12 * (s.k : ℝ)) ^ 2) :
    2 *
      (((s.lowGoods (G.outNeighbors v).card : ℝ) *
          (3 * s.claimThreeComparisonTolerance ε / 2) +
        (s.middleGoods (G.outNeighbors v).card : ℝ) *
          s.claimThreeComparisonTolerance ε +
        s.claimThreeWireError G ε v) / 2 + 1 / 4000) <
          (1 : ℝ) / 200 ∧
    (64 * ε * 3 *
      ((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ)) /
        (((1 : ℝ) / 200) *
          ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ))) +
      ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) * ε +
      6 * ((s.targetRolePayersFin G
        (fun r => r = .lower v)).card : ℝ) * ε ≤
        (1 : ℝ) / 200 ∧
    5 * ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) * ε +
      (120 * ε *
        ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ)) /
          (((1 : ℝ) / 200) *
            ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ))) +
      6 * ((s.targetRolePayersFin G
        (fun r => r = .lower v)).card : ℝ) * ε ≤
        (1 : ℝ) / 200 := by
  have hη : 0 ≤ s.claimThreeComparisonTolerance ε := by
    exact s.comparisonTolerance_nonneg ε hε
  obtain ⟨hscaledε, hscaledη⟩ :=
    s.claimThree_scaledErrors_of_sourceAccuracy hr e ε he hε haccuracy
  exact s.claimThree_numericalHierarchy_of_scaledErrors
    G hG v ε hε hη hscaledε hscaledη

/-- The repaired Claim 3 market decoder with every numerical error
budget discharged.  Equalized group prices and the sharp Claim 2
comparisons remain the only market-specific premises. -/
theorem thresholdSolution_of_marketClaimTwo_sourceAccuracy
    (hG : G.IsAdmissible) (hr : 1000 ≤ s.r)
    (e ε : ℝ) (he : e ≤ 1 / 1000000000000)
    (hε : 0 < ε) (hεhi : ε ≤ 1 / 100)
    (haccuracy : ε ≤ e / (12 * (s.k : ℝ)) ^ 2)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (q m rF rU : Fin n → ℝ)
    (hpriceF : ∀ v : Fin n, ∀ g ∈
      s.goodSetFin G hG (s.floorReferenceGoodSet G v),
      p g = rF v)
    (hpriceL : ∀ v : Fin n, ∀ g ∈
      s.goodSetFin G hG (s.lowGoodSet G v), p g = q v)
    (hpriceM : ∀ v : Fin n, ∀ g ∈
      s.goodSetFin G hG (s.middleGoodSet G v), p g = m v)
    (hpriceH : ∀ v : Fin n, ∀ g ∈
      s.goodSetFin G hG (s.highGoodSet G v),
      p g = s.highGroupMinimumPrice G hG p v)
    (hpriceU : ∀ v : Fin n, ∀ g ∈
      s.goodSetFin G hG (s.upperReferenceGoodSet G v),
      p g = rU v)
    (hqm : ∀ v : Fin n,
      |q v - m v / 2| ≤ s.claimThreeComparisonTolerance ε)
    (hmP : ∀ v : Fin n,
      |m v - s.highGroupMinimumPrice G hG p v / 2| ≤
        s.claimThreeComparisonTolerance ε) :
    G.IsThresholdSolution ((1 : ℝ) / 200)
      (s.decodeThreshold G hG p) := by
  have hnum (v : Fin n) :=
    s.claimThree_numericalHierarchy_of_sourceAccuracy
      G hG hr v e ε he (le_of_lt hε) haccuracy
  exact s.thresholdSolution_of_marketClaimTwoAndNumerics
    G hG e ε (by linarith : e ≤ 1 / 10000000)
    hε hεhi haccuracy x p hHZ q m rF rU
    hpriceF hpriceL hpriceM hpriceH hpriceU hqm hmP
    (fun v => (hnum v).1)
    (fun v => (hnum v).2.1)
    (fun v => (hnum v).2.2)

end ThresholdMarketScale
end FairDivision.FE.Hardness
