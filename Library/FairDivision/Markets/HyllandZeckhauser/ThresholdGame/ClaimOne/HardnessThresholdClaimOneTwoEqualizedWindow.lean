import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimOne.HardnessThresholdClaimOneTwoGroupFields
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimOne.HardnessThresholdClaimOneTwoAbsorption
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketDecoderBasic

/-!
# Claim 1/2 window for the actual decoded high-group price

Every price field needed by the Claim 1/2 market estimates is obtained from
minimum-price equalization of utility-identical goods. The middle lower
bound follows from an actual floor buyer and actual middle good. This leaves
no separate role-price or incoming-wire-window hypothesis at the price
window endpoint. The high-group price is identified with the decoder's
`highGroupMinimumPrice`, rather than an arbitrary existential field.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- At the manuscript's quadratic accuracy scale, every decoded high-group
minimum price lies in the effective Claim 1/2 interval. This statement
uses the actual restricted-HZ market and no externally supplied price
window; the downstream switch and account estimates remain separate. -/
theorem highGroupMinimumPrice_effectiveWindow_of_restrictedHZ
    (hG : G.IsAdmissible) (v : Fin n)
    (e ε : ℝ) (he : e ≤ 1) (hε : 0 < ε)
    (haccuracy : ε ≤ e / (12 * (s.k : ℝ)) ^ 2)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p) :
    ((s.lowerEndpoint : ℚ) : ℝ) -
        (((s.referenceTolerance : ℚ) : ℝ) + 677 * (s.k : ℝ) * ε) ≤
          s.highGroupMinimumPrice G hG p v ∧
      s.highGroupMinimumPrice G hG p v ≤
        ((s.upperEndpoint : ℚ) : ℝ) +
          (((s.referenceTolerance : ℚ) : ℝ) + 677 * (s.k : ℝ) * ε) := by
  classical
  let peq := hzGroupMinimumPrice (s.marketGoodGroupTag G hG) p
  have hHZeq : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x peq :=
    s.restrictedHZ_of_marketGroupMinimumPrice G hG ε x p hHZ
  obtain ⟨rF, hpriceF⟩ := s.floorReferenceGroup_minPrice_uniform
    G hG v p
  obtain ⟨rU, hpriceU⟩ := s.upperReferenceGroup_minPrice_uniform
    G hG v p
  obtain ⟨m, hpriceM⟩ := s.middleGroup_minPrice_uniform G hG v p
  obtain ⟨P, hpriceH⟩ := s.highGroup_minPrice_uniform G hG v p
  let lowPrice : Fin n → ℝ := fun u =>
    Classical.choose (s.lowGroup_minPrice_uniform G hG u p)
  let floorPrice : Fin n → ℝ := fun u =>
    Classical.choose (s.floorReferenceGroup_minPrice_uniform G hG u p)
  have hpriceL : ∀ u ∈ G.inNeighbors v,
      ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G u),
        peq g = lowPrice u := by
    intro u _ g hg
    exact Classical.choose_spec
      (s.lowGroup_minPrice_uniform G hG u p) g hg
  have hpriceFwire : ∀ u ∈ G.inNeighbors v,
      ∀ g ∈ s.goodSetFin G hG (s.floorReferenceGoodSet G u),
        peq g = floorPrice u := by
    intro u _ g hg
    exact Classical.choose_spec
      (s.floorReferenceGroup_minPrice_uniform G hG u p) g hg
  obtain ⟨i, gL, gM, hi, hgL, hgM⟩ :=
    s.floorRow_named_witness G hG v
  have hε0 : 0 ≤ ε := le_of_lt hε
  have hsmall := s.scale_mul_error_le_oneTenThousand_of_source_accuracy
    e ε he hε0 haccuracy
  have hεhi : ε ≤ 1 / 100 := by
    have hk : (1 : ℝ) ≤ (s.k : ℝ) := by
      exact_mod_cast (show 1 ≤ s.k from
        (by decide : 1 ≤ 28032).trans s.k_lower)
    nlinarith [hsmall]
  have hfloorRows := s.floorBuyerFin_referenceWindow_and_targetLower_of_uniform
    G hG v i gL gM hi hgL hgM ε rF hε0 hεhi
    x peq hHZeq hpriceF
  have hm : rF - 64 * ε ≤ m := by
    calc
      rF - 64 * ε ≤ peq gM := hfloorRows.2.2.2
      _ = m := hpriceM gM hgM
  have hwindow := s.upperBuyerFin_effectiveHighPrice_window_of_floorRows
    G hG v e ε rF rU m P lowPrice floorPrice
    he hε haccuracy x peq hHZeq
    hpriceF hpriceU hpriceM hpriceH hpriceL hpriceFwire hm
  have hrepTyped :
      s.highGoodRepresentative G v ∈ s.highGoodSet G v := by
    apply (s.mem_highGoodSet_iff_goodRole G v _).2
    rfl
  have hrepFin :
      (s.goodEquivFin G hG) (s.highGoodRepresentative G v) ∈
        s.goodSetFin G hG (s.highGoodSet G v) := by
    apply (s.mem_goodSetFin_iff G hG (s.highGoodSet G v) _).2
    simpa using hrepTyped
  have hP : s.highGroupMinimumPrice G hG p v = P := by
    simpa [highGroupMinimumPrice, peq] using
      hpriceH ((s.goodEquivFin G hG) (s.highGoodRepresentative G v))
        hrepFin
  rw [hP]
  exact hwindow

/-- The same actual-market interval with the reference and approximation
errors absorbed into the paper's explicit smallness budgets. -/
theorem highGroupMinimumPrice_smallWindow_of_restrictedHZ
    (hG : G.IsAdmissible) (v : Fin n)
    (e ε : ℝ) (he : e ≤ 1 / 1000000) (hε : 0 < ε)
    (haccuracy : ε ≤ e / (12 * (s.k : ℝ)) ^ 2)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p) :
    (((s.referenceTolerance : ℚ) : ℝ) +
        677 * (s.k : ℝ) * ε) /
        (((s.upperEndpoint : ℚ) : ℝ) -
          ((s.lowerEndpoint : ℚ) : ℝ)) ≤ 1 / 10000 ∧
      (((s.upperEndpoint : ℚ) : ℝ) -
          ((s.lowerEndpoint : ℚ) : ℝ)) +
        2 * (((s.referenceTolerance : ℚ) : ℝ) +
          677 * (s.k : ℝ) * ε) ≤ 1 / 50000 ∧
      (7 / 2 : ℝ) ≤ s.highGroupMinimumPrice G hG p v ∧
        s.highGroupMinimumPrice G hG p v ≤ 22 / 5 := by
  have hwindow := s.highGroupMinimumPrice_effectiveWindow_of_restrictedHZ
    G hG v e ε (by linarith : e ≤ 1) hε haccuracy x p hHZ
  exact s.effectiveHighPrice_window_and_smallness_of_source_accuracy
    e ε (s.highGroupMinimumPrice G hG p v)
    (le_of_lt hε) haccuracy he hwindow

end ThresholdMarketScale
end FairDivision.FE.Hardness
