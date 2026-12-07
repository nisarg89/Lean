import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Decoding.HardnessThresholdDecodeClipError
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketScaleIdentities

/-!
# Price-window error of the clipped threshold decoder

Claim 2 places every high-group price in an enlarged encoding interval.
The elementary estimate here converts that actual price window to the
clipping error used in Claim 3. It keeps the interval tolerance explicit.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A price in `[L-η,U+η]` has encoded value within `η/(U-L)` of its
unit-interval clipping. -/
theorem priceWindow_encoded_clip_abs_le
    (L U η p : ℝ) (hgap : 0 < U - L) (hη : 0 ≤ η)
    (hlo : L - η ≤ p) (hhi : p ≤ U + η) :
    |(p - L) / (U - L) -
      ThresholdMarketScale.clipUnit ((p - L) / (U - L))| ≤
      η / (U - L) := by
  have hηdiv : 0 ≤ η / (U - L) := div_nonneg hη (le_of_lt hgap)
  have hlow : -(η / (U - L)) ≤ (p - L) / (U - L) := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hgap)
  have hhighRaw : (p - L) / (U - L) ≤
      (U + η - L) / (U - L) :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hgap)
  have hright : (U + η - L) / (U - L) =
      1 + η / (U - L) := by
    have hne : U - L ≠ 0 := ne_of_gt hgap
    field_simp [hne]
    ring
  have hhigh : (p - L) / (U - L) ≤
      1 + η / (U - L) := by rw [← hright]; exact hhighRaw
  simpa using clipUnit_abs_error
    ((p - L) / (U - L)) (η / (U - L)) (η / (U - L))
      hηdiv hηdiv hlow hhigh

/-- The incoming-neighbor clipping loss is at most one tolerance per
incoming edge. This is the finite-sum form needed by the residual account. -/
theorem priceWindow_encoded_clip_sum_abs_le
    {α : Type*} [DecidableEq α]
    (neighbors : Finset α) (p : α → ℝ)
    (L U η : ℝ) (hgap : 0 < U - L) (hη : 0 ≤ η)
    (hwindow : ∀ u ∈ neighbors,
      L - η ≤ p u ∧ p u ≤ U + η) :
    |(∑ u ∈ neighbors, (p u - L) / (U - L)) -
      (∑ u ∈ neighbors,
        ThresholdMarketScale.clipUnit ((p u - L) / (U - L)))| ≤
      (neighbors.card : ℝ) * (η / (U - L)) := by
  classical
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ u ∈ neighbors,
        ((p u - L) / (U - L) -
          ThresholdMarketScale.clipUnit ((p u - L) / (U - L)))| ≤
        ∑ u ∈ neighbors,
          |(p u - L) / (U - L) -
            ThresholdMarketScale.clipUnit ((p u - L) / (U - L))| :=
              Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _u ∈ neighbors, η / (U - L) := by
      apply Finset.sum_le_sum
      intro u hu
      exact priceWindow_encoded_clip_abs_le L U η (p u)
        hgap hη (hwindow u hu).1 (hwindow u hu).2
    _ = (neighbors.card : ℝ) * (η / (U - L)) := by simp

namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Claim 2's concrete high-price window supplies the clipping estimate
for the actual minimum-price decoder at one graph vertex. -/
theorem decodeThreshold_priceWindow_clip_abs_le
    (hG : G.IsAdmissible)
    (p : Fin (s.marketSize G) → ℝ) (v : Fin n) (η : ℝ)
    (hη : 0 ≤ η)
    (hlo : (s.lowerEndpoint : ℝ) - η ≤
      s.highGroupMinimumPrice G hG p v)
    (hhi : s.highGroupMinimumPrice G hG p v ≤
      (s.upperEndpoint : ℝ) + η) :
    |((s.highGroupMinimumPrice G hG p v -
        (s.lowerEndpoint : ℝ)) /
          ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ))) -
      s.decodeThreshold G hG p v| ≤
      η / ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ)) := by
  have hgap : (0 : ℝ) <
      (s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ) := by
    exact_mod_cast s.endpointGap_pos
  unfold decodeThreshold
  exact priceWindow_encoded_clip_abs_le _ _ _ _ hgap hη hlo hhi

end ThresholdMarketScale
end FairDivision.FE.Hardness
