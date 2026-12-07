import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Switches.HardnessThresholdIdealWindowResidual

/-!
# A concrete smallness target for Claim 3's ideal residual

The manuscript scale has at most two incoming and two outgoing wires.
This finite arithmetic shows that a relative clipping tolerance at most
1/10000 and an enlarged high-price width at most 1/50000 make the
ideal residual error below 1/4000. The separate exact-scale arithmetic
must supply these two premises from k, r, and the Claim 2 price window.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

theorem idealWindow_error_numeric_small
    (A B τ d : ℝ)
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : A ≤ 2) (hB : B ≤ 2)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 10000)
    (hd0 : 0 ≤ d) (hd : d ≤ 1 / 50000) :
    ((A + B) * ((5 / 48) * (3 + 2 * τ) * d)) / 2 +
      A * τ ≤ 1 / 4000 := by
  have hM : 3 + 2 * τ ≤ 4 := by linarith
  have hM0 : 0 ≤ 3 + 2 * τ := by linarith
  have hMd₁ := mul_le_mul_of_nonneg_right hM hd0
  have hMd₂ := mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 4)
  have hMd : (3 + 2 * τ) * d ≤ 4 / 50000 := by
    nlinarith [hMd₁, hMd₂]
  have hCbound : (5 / 48) * (3 + 2 * τ) * d ≤ 1 / 120000 := by
    have h := mul_le_mul_of_nonneg_left hMd
      (by norm_num : (0 : ℝ) ≤ 5 / 48)
    nlinarith [h]
  have hC0 : 0 ≤ (5 / 48) * (3 + 2 * τ) * d := by positivity
  have hcount : A + B ≤ 4 := by linarith
  have hWire₁ := mul_le_mul_of_nonneg_right hcount hC0
  have hWire₂ := mul_le_mul_of_nonneg_left hCbound
    (by norm_num : (0 : ℝ) ≤ 4)
  have hClip₁ := mul_le_mul_of_nonneg_right hA hτ0
  have hClip₂ := mul_le_mul_of_nonneg_left hτ
    (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith [hWire₁, hWire₂, hClip₁, hClip₂]

/-- The exact ideal target account is within 1/4000 of the clipped
incoming threshold sum under explicit degree and scale estimates. -/
theorem idealResidual_window_abs_le_oneFourThousand
    {α : Type*} [DecidableEq α]
    (incoming outgoing : Finset α) (p : α → ℝ) (root : α)
    (L U η Φ : ℝ)
    (hgap : 0 < U - L) (hη : 0 ≤ η)
    (hL : 7 / 2 ≤ L - η) (hU : U + η ≤ 22 / 5)
    (hwindow : ∀ u ∈ insert root (incoming ∪ outgoing),
      L - η ≤ p u ∧ p u ≤ U + η)
    (hIn : incoming.card ≤ 2) (hOut : outgoing.card ≤ 2)
    (hτ : η / (U - L) ≤ 1 / 10000)
    (hd : U - L + 2 * η ≤ 1 / 50000)
    (hresidual :
      Φ = 2 * (∑ u ∈ incoming, (p u - L) / (U - L)) - 1 -
        ((∑ u ∈ incoming,
            idealWireHighError ((p u - L) / (U - L)) (p u) (p root)) -
          (∑ u ∈ outgoing,
            idealWireHighError ((p root - L) / (U - L)) (p root) (p u)))) :
    |Φ / 2 -
      ((∑ u ∈ incoming,
        clipUnit ((p u - L) / (U - L))) - 1 / 2)| ≤ 1 / 4000 := by
  have hraw := idealResidual_window_estimate
    incoming outgoing p root L U η Φ hgap hη hL hU
    hwindow hresidual
  have hτ0 : 0 ≤ η / (U - L) :=
    div_nonneg hη (le_of_lt hgap)
  have hd0 : 0 ≤ U - L + 2 * η := by linarith
  have hInReal : ((incoming.card : ℕ) : ℝ) ≤ 2 := by
    exact_mod_cast hIn
  have hOutReal : ((outgoing.card : ℕ) : ℝ) ≤ 2 := by
    exact_mod_cast hOut
  have hsmall := idealWindow_error_numeric_small
    (incoming.card : ℝ) (outgoing.card : ℝ)
    (η / (U - L)) (U - L + 2 * η)
    (by positivity) (by positivity)
    hInReal hOutReal hτ0 hτ hd0 hd
  exact hraw.trans (by simpa only [Nat.cast_add] using hsmall)

end ThresholdMarketScale
end FairDivision.FE.Hardness
