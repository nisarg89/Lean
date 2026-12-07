import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Switches.HardnessThresholdSignedIdealWireError
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Accounts.HardnessThresholdPriceWindowClip

/-!
# Claim 3 ideal residual under the common high-price window

This combines the signed wire expansion with decoder clipping. The exact
ideal target-account identity is a named input, supplied by the market's
population and revenue identities. The bound applies to the untruncated
encoded prices, including those just outside the unit interval.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

theorem idealResidual_window_estimate
    {α : Type*} [DecidableEq α]
    (incoming outgoing : Finset α) (p : α → ℝ) (root : α)
    (L U η Φ : ℝ)
    (hgap : 0 < U - L) (hη : 0 ≤ η)
    (hL : 7 / 2 ≤ L - η) (hU : U + η ≤ 22 / 5)
    (hwindow : ∀ u ∈ insert root (incoming ∪ outgoing),
      L - η ≤ p u ∧ p u ≤ U + η)
    (hresidual :
      Φ = 2 * (∑ u ∈ incoming, (p u - L) / (U - L)) - 1 -
        ((∑ u ∈ incoming,
            idealWireHighError ((p u - L) / (U - L)) (p u) (p root)) -
          (∑ u ∈ outgoing,
            idealWireHighError ((p root - L) / (U - L)) (p root) (p u)))) :
    |Φ / 2 -
      ((∑ u ∈ incoming,
        clipUnit ((p u - L) / (U - L))) - 1 / 2)| ≤
      (((incoming.card + outgoing.card : ℕ) : ℝ) *
        ((5 / 48) * (3 + 2 * (η / (U - L))) *
          (U - L + 2 * η))) / 2 +
      (incoming.card : ℝ) * (η / (U - L)) := by
  classical
  let signed : ℝ :=
    (∑ u ∈ incoming,
        idealWireHighError ((p u - L) / (U - L)) (p u) (p root)) -
      (∑ u ∈ outgoing,
        idealWireHighError ((p root - L) / (U - L)) (p root) (p u))
  let encoded : ℝ := ∑ u ∈ incoming, (p u - L) / (U - L)
  let clipped : ℝ := ∑ u ∈ incoming, clipUnit ((p u - L) / (U - L))
  let wireCap : ℝ :=
    ((incoming.card + outgoing.card : ℕ) : ℝ) *
      ((5 / 48) * (3 + 2 * (η / (U - L))) *
        (U - L + 2 * η))
  let clipCap : ℝ := (incoming.card : ℝ) * (η / (U - L))
  have hwire : |signed| ≤ wireCap :=
    idealIncidentSignedError_abs_le_of_window incoming outgoing p root
      L U η hgap hη hL hU hwindow
  have hclip : |encoded - clipped| ≤ clipCap := by
    apply priceWindow_encoded_clip_sum_abs_le incoming p L U η hgap hη
    intro u hu
    exact hwindow u (Finset.mem_insert_of_mem
      (Finset.mem_union_left outgoing hu))
  have hhalf : |signed / 2| ≤ wireCap / 2 := by
    have h := div_le_div_of_nonneg_right hwire (by norm_num : (0 : ℝ) ≤ 2)
    simpa [abs_div] using h
  have hformula : Φ = 2 * encoded - 1 - signed := hresidual
  calc
    |Φ / 2 - (clipped - 1 / 2)| =
        |(encoded - clipped) - signed / 2| := by
          rw [hformula]
          ring
    _ ≤ |encoded - clipped| + |signed / 2| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        abs_sub_le (encoded - clipped) 0 (signed / 2)
    _ ≤ wireCap / 2 + clipCap := by linarith

end ThresholdMarketScale
end FairDivision.FE.Hardness
