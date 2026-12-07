import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Switches.HardnessThresholdEffectiveHighWindow
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoQuarterPrice

/-!
# Accuracy hierarchy for the effective Claim 2 high-price window

The actual market tolerance is η_eff = η_ref + 677 k ε, not merely
η_ref. Because the manuscript lets its fixed accuracy constant be
chosen sufficiently small, taking e_a ≤ 1/1000000 makes the two explicit
Claim 3 ideal-residual scale conditions hold at k ≥ 28032. This is an
arithmetic bridge; the Claim 1/2 market inequalities supplying the window
remain separate.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

/-- Any positive fixed source accuracy allowance can be decreased to
the explicit micro-accuracy used by the ideal-residual arithmetic. -/
theorem exists_source_accuracy_constant_le_oneMillion
    (e₀ : ℚ) (he₀ : 0 < e₀) :
    ∃ e : ℚ, 0 < e ∧ e ≤ e₀ ∧ e ≤ 1 / 1000000 := by
  refine ⟨min e₀ (1 / 1000000), ?_,
    min_le_left _ _, min_le_right _ _⟩
  exact lt_min he₀ (by norm_num)

/-- The very narrow effective window automatically satisfies the coarse
high/low price separation used in the ideal-wire denominator. -/
theorem effectiveWindow_wireCutoffs_of_smallWidth
    (L U ηeff : ℝ)
    (hL : 39 / 10 ≤ L) (hU : U ≤ 4)
    (hgap : 0 < U - L)
    (hwidth : U - L + 2 * ηeff ≤ 1 / 50000) :
    7 / 2 ≤ L - ηeff ∧ U + ηeff ≤ 22 / 5 := by
  have hη : ηeff ≤ 1 / 100000 := by linarith
  constructor <;> linarith

theorem effectiveWindow_small_of_quadratic_accuracy
    (k η ε e : ℝ)
    (hk : 28032 ≤ k) (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / (40000 * k))
    (hε0 : 0 ≤ ε)
    (hε : ε ≤ e / (144 * k ^ 2))
    (he : e ≤ 1 / 1000000) :
    (η + 677 * k * ε) / (1 / (2 * k)) ≤ 1 / 10000 ∧
      1 / (2 * k) + 2 * (η + 677 * k * ε) ≤ 1 / 50000 := by
  have hk0 : 0 < k := by linarith
  have hden : 0 < 144 * k ^ 2 := by positivity
  have hquad : ε * (144 * k ^ 2) ≤ e :=
    (le_div_iff₀ hden).mp hε
  have hηmul : k * η ≤ 1 / 40000 := by
    calc
      k * η ≤ k * (1 / (40000 * k)) :=
        mul_le_mul_of_nonneg_left hη (le_of_lt hk0)
      _ = 1 / 40000 := by
        field_simp [ne_of_gt hk0]
  have hεmul : 677 * k * k * ε ≤ 1 / 40000 := by
    nlinarith [hquad, he]
  let d : ℝ := 1 / (2 * k)
  let eff : ℝ := η + 677 * k * ε
  have hd0 : 0 < d := by dsimp [d]; positivity
  have heffMul : k * eff ≤ 1 / 20000 := by
    dsimp [eff]
    nlinarith [hηmul, hεmul]
  have heffLe : eff ≤ d / 10000 := by
    have h := (le_div_iff₀ hk0).2
      (show eff * k ≤ 1 / 20000 by nlinarith [heffMul])
    have hid : (1 / 20000 : ℝ) / k = d / 10000 := by
      dsimp [d]
      field_simp [ne_of_gt hk0]
      ring
    rw [hid] at h
    exact h
  have hdLe : d ≤ 1 / 56064 := by
    dsimp [d]
    apply (div_le_iff₀ (by positivity : 0 < 2 * k)).2
    nlinarith [hk]
  have hwidth : d + 2 * eff ≤ 1 / 50000 := by
    nlinarith [heffLe, hdLe]
  constructor
  · exact (div_le_iff₀ hd0).2 (by nlinarith [heffLe])
  · exact hwidth


/-- The manuscript's adjustable fixed accuracy constant can be chosen
small enough to control the *effective* tolerance at this concrete
market scale. This does not itself prove the market's Claim 1/2 price
window. -/
theorem scale_effectiveWindow_small_of_source_accuracy
    (s : ThresholdMarketScale) (e ε : ℝ)
    (hε0 : 0 ≤ ε)
    (hε : ε ≤ e / (12 * (s.k : ℝ)) ^ 2)
    (he : e ≤ 1 / 1000000) :
    (((s.referenceTolerance : ℚ) : ℝ) +
        677 * (s.k : ℝ) * ε) /
        (((s.upperEndpoint : ℚ) : ℝ) -
          ((s.lowerEndpoint : ℚ) : ℝ)) ≤ 1 / 10000 ∧
      (((s.upperEndpoint : ℚ) : ℝ) -
          ((s.lowerEndpoint : ℚ) : ℝ)) +
        2 * (((s.referenceTolerance : ℚ) : ℝ) +
          677 * (s.k : ℝ) * ε) ≤ 1 / 50000 := by
  have hk : (28032 : ℝ) ≤ (s.k : ℝ) := by
    exact_mod_cast s.k_lower
  have hηq := (s.floor_referenceTolerance_window).1
  have hη0 : (0 : ℝ) ≤ (s.referenceTolerance : ℝ) := by
    exact_mod_cast hηq
  have hη := s.referenceTolerance_le_inverseScale
  have hdenEq : (12 * (s.k : ℝ)) ^ 2 =
      144 * (s.k : ℝ) ^ 2 := by ring
  rw [hdenEq] at hε
  have hsmall := effectiveWindow_small_of_quadratic_accuracy
    (s.k : ℝ) (s.referenceTolerance : ℝ) ε e
    hk hη0 hη hε0 hε he
  have hgapEq :
      ((s.upperEndpoint : ℚ) : ℝ) -
        ((s.lowerEndpoint : ℚ) : ℝ) =
      1 / (2 * (s.k : ℝ)) := by
    have hcast := congrArg (fun q : ℚ => (q : ℝ)) s.endpointGap_eq
    simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_one,
      Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast] using hcast
  rw [← hgapEq] at hsmall
  exact hsmall

end ThresholdMarketScale
end FairDivision.FE.Hardness
