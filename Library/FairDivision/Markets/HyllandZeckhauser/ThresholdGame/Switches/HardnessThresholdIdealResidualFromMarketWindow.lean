import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimOne.HardnessThresholdClaimOneTwoEqualizedWindow
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Switches.HardnessThresholdIdealWindowSmallness

/-!
# Claim 3 ideal residual with the actual Claim 1/2 market window

The ideal signed-wire calculation previously took a common high-price
window as an independent premise. This source bridge derives that window
at every graph vertex from the restricted-HZ market, then applies the
adjustable manuscript accuracy hierarchy. The exact ideal account identity
is still a separate algebraic premise; actual-to-ideal payment transfer is
also separate.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The ideal target residual is within `1/4000` of the clipped incoming
threshold sum, with no independent price-window or numerical smallness
premise. Its only extra input is the exact ideal target-account identity. -/
theorem idealResidual_small_of_restrictedHZ_marketWindow
    (hG : G.IsAdmissible) (v : Fin n)
    (e ε Φ : ℝ) (he : e ≤ 1 / 1000000) (hε : 0 < ε)
    (haccuracy : ε ≤ e / (12 * (s.k : ℝ)) ^ 2)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hresidual :
      Φ = 2 * (∑ u ∈ G.inNeighbors v,
          (s.highGroupMinimumPrice G hG p u -
            (s.lowerEndpoint : ℝ)) /
            ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ))) - 1 -
        ((∑ u ∈ G.inNeighbors v,
            idealWireHighError
              ((s.highGroupMinimumPrice G hG p u -
                  (s.lowerEndpoint : ℝ)) /
                ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ)))
              (s.highGroupMinimumPrice G hG p u)
              (s.highGroupMinimumPrice G hG p v)) -
          (∑ u ∈ G.outNeighbors v,
            idealWireHighError
              ((s.highGroupMinimumPrice G hG p v -
                  (s.lowerEndpoint : ℝ)) /
                ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ)))
              (s.highGroupMinimumPrice G hG p v)
              (s.highGroupMinimumPrice G hG p u)))) :
    |Φ / 2 -
      ((∑ u ∈ G.inNeighbors v,
        s.decodeThreshold G hG p u) - 1 / 2)| ≤ 1 / 4000 := by
  classical
  let highPrice : Fin n → ℝ :=
    s.highGroupMinimumPrice G hG p
  let L : ℝ := (s.lowerEndpoint : ℝ)
  let U : ℝ := (s.upperEndpoint : ℝ)
  let ηeff : ℝ := (s.referenceTolerance : ℝ) +
    677 * (s.k : ℝ) * ε
  have hη0 : 0 ≤ ηeff := by
    have hηq := (s.floor_referenceTolerance_window).1
    have hηr : (0 : ℝ) ≤ (s.referenceTolerance : ℝ) := by
      exact_mod_cast hηq
    have hk : (0 : ℝ) ≤ (s.k : ℝ) := by positivity
    dsimp [ηeff]
    exact add_nonneg hηr
      (mul_nonneg
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 677) hk)
        (le_of_lt hε))
  have hgap : 0 < U - L := by
    dsimp [U, L]
    exact_mod_cast s.endpointGap_pos
  have hwindow : ∀ u ∈
      insert v (G.inNeighbors v ∪ G.outNeighbors v),
      L - ηeff ≤ highPrice u ∧ highPrice u ≤ U + ηeff := by
    intro u _
    exact s.highGroupMinimumPrice_effectiveWindow_of_restrictedHZ
      G hG u e ε (by linarith : e ≤ 1)
      hε haccuracy x p hHZ
  have hscale := s.highGroupMinimumPrice_smallWindow_of_restrictedHZ
    G hG v e ε he hε haccuracy x p hHZ
  have hLq := s.floor_lowerEndpoint_window
  have hLr : (39 / 10 : ℝ) ≤ L := by
    dsimp [L]
    have hcast := (Rat.cast_le (K := ℝ)).2 hLq.1
    simpa only [Rat.cast_div, Rat.cast_ofNat] using hcast
  have hUq : s.upperEndpoint ≤ 4 := by
    unfold upperEndpoint
    have hk : (0 : ℚ) < (s.k : ℚ) := by
      exact_mod_cast (lt_of_lt_of_le
        (by decide : 0 < 28032) s.k_lower)
    have hfrac : (0 : ℚ) ≤ 1 / (4 * (s.k : ℚ)) := by positivity
    linarith
  have hUr : U ≤ 4 := by
    dsimp [U]
    exact_mod_cast hUq
  obtain ⟨hL, hU⟩ := effectiveWindow_wireCutoffs_of_smallWidth
    L U ηeff hLr hUr hgap hscale.2.1
  have hmain := idealResidual_window_abs_le_oneFourThousand
    (G.inNeighbors v) (G.outNeighbors v) highPrice v
    L U ηeff Φ hgap hη0 hL hU hwindow
    (hG.2.1 v) (hG.2.2 v).2
    hscale.1 hscale.2.1 (by simpa [highPrice, L, U] using hresidual)
  simpa [decodeThreshold, highPrice, L, U] using hmain

end ThresholdMarketScale
end FairDivision.FE.Hardness
