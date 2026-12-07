import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketScaleIdentities

/-!
# Exact wire-payment identity in Lemma 4.20, Claim 3

For middle utility `a = 1/2`, the source wire buyer's ideal high-good
expenditure is `K p_v (1-p_u/4)/(p_v-p_u/4)`.  The identity below separates
the encoded contribution `3-2 ξ_u` from the signed price-difference error.
The identification of this ideal expression with *actual* HZ purchases and
the bound on its error are separate Claim 3 obligations.

The focused theorem and axiom audit compiled on 2026-10-31.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

/-- Exact high-good expenditure of one ideal wire population. -/
noncomputable def idealWireHighPayment (K pSource pTarget : ℝ) : ℝ :=
  K * pTarget * (1 - pSource / 4) / (pTarget - pSource / 4)

/-- The signed error when the target and source high prices differ. -/
noncomputable def idealWireHighError (ξ pSource pTarget : ℝ) : ℝ :=
  (3 - 2 * ξ) * (pSource - pTarget) /
    (4 * (pTarget - pSource / 4))

/-- Pure algebra behind the paper's wire-payment expansion.  The separate
scale identity below supplies `hscale` for the concrete market. -/
theorem idealWireHighPayment_eq_encoded_add_error
    (K pSource pTarget ξ : ℝ)
    (hscale : K * (1 - pSource / 4) = (3 / 4) * (3 - 2 * ξ))
    (hden : pTarget - pSource / 4 ≠ 0) :
    idealWireHighPayment K pSource pTarget =
      (3 - 2 * ξ) + idealWireHighError ξ pSource pTarget := by
  unfold idealWireHighPayment idealWireHighError
  calc
    K * pTarget * (1 - pSource / 4) / (pTarget - pSource / 4) =
        (K * (1 - pSource / 4)) * pTarget /
          (pTarget - pSource / 4) := by ring
    _ = ((3 / 4) * (3 - 2 * ξ)) * pTarget /
          (pTarget - pSource / 4) := by rw [hscale]
    _ = (3 - 2 * ξ) +
          (3 - 2 * ξ) * (pSource - pTarget) /
            (4 * (pTarget - pSource / 4)) := by
      have hden4 : pTarget * 4 - pSource ≠ 0 := by
        intro h
        apply hden
        linarith
      field_simp [hden, hden4]
      linear_combination (3 - 2 * ξ) * (mul_inv_cancel₀ hden4)

/-- The concrete `K=12k`, `L=4-3/(4k)`, `U-L=1/(2k)` scale makes the
wire's leading term exactly `3-2 ξ_u`. -/
theorem idealWire_scale_identity (k : ℕ) (hk : 0 < k)
    (pSource : ℝ) :
    (12 * (k : ℝ)) * (1 - pSource / 4) =
      (3 / 4) *
        (3 - 2 * ((pSource - (4 - 3 / (4 * (k : ℝ)))) /
          (1 / (2 * (k : ℝ))))) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  field_simp [hk0]
  ring

/-- The ideal-wire error estimate of Lemma 4.10 under its explicit
high-price-window inputs.  Claim 3 still needs the actual-to-ideal
`O(K²ε)` replacement error for approximate demand. -/
theorem idealWireHighError_abs_le
    (ξ pSource pTarget L D : ℝ)
    (hD : 0 ≤ D)
    (hmain : |3 - 2 * ξ| ≤ 3)
    (hdiff : |pSource - pTarget| ≤ D)
    (hL : 1 < L)
    (hden : L - 1 ≤ pTarget - pSource / 4) :
    |idealWireHighError ξ pSource pTarget| ≤
      (3 / 4) * D / (L - 1) := by
  have hdenPos : 0 < pTarget - pSource / 4 := by linarith
  have hnum : |3 - 2 * ξ| * |pSource - pTarget| ≤ 3 * D :=
    mul_le_mul hmain hdiff (abs_nonneg _) (by norm_num)
  have hden4 : 0 < 4 * (pTarget - pSource / 4) := by positivity
  have hL4 : 0 < 4 * (L - 1) := by positivity
  calc
    |idealWireHighError ξ pSource pTarget| =
        (|3 - 2 * ξ| * |pSource - pTarget|) /
          (4 * (pTarget - pSource / 4)) := by
            simp [idealWireHighError, abs_div, abs_mul, abs_of_pos hdenPos,
              abs_of_pos hden4]
    _ ≤ (3 * D) / (4 * (pTarget - pSource / 4)) :=
      div_le_div_of_nonneg_right hnum (le_of_lt hden4)
    _ ≤ (3 * D) / (4 * (L - 1)) := by
      apply div_le_div_of_nonneg_left (by positivity) hL4
      linarith
    _ = (3 / 4) * D / (L - 1) := by
      have hL0 : L - 1 ≠ 0 := ne_of_gt (by linarith)
      field_simp [hL0]

end ThresholdMarketScale
end FairDivision.FE.Hardness
