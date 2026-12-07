import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoComparisonBudget
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoMiddleUpper
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoQuarterPrice

/-!
# Numerical windows used after the first Claim 2 comparisons

The cheap-low mixed-demand argument needs `q<1`, `1<m≤3`, and the
concrete middle-revenue floor. These follow arithmetically from the
Claim 1 high interval, the two already proved upper comparisons, the
middle lower comparison, and the small comparison tolerance. No extra
market hypothesis is needed for these numerical windows.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Abstract endpoint arithmetic behind the downstream Claim 2 windows. -/
theorem claimTwo_derivedWindows_scalar
    (L U T ηWindow η P m q : ℝ)
    (hgap : 0 < U - L) (hgaphi : U - L ≤ 1 / 2)
    (hη : η ≤ (U - L) / 10000)
    (hWindow : ηWindow ≤ η)
    (hU : U ≤ 4) (hT : 3 / 2 ≤ T)
    (hquarter : U / 4 + (U - L) / 8 = 1)
    (hLmargin : L / 2 = T + (U - L) / 4)
    (hPlo : L - ηWindow ≤ P)
    (hPhi : P ≤ U + ηWindow)
    (hmlo : P / 2 - η ≤ m)
    (hmhi : m ≤ P / 2 + η)
    (hqhi : q ≤ m / 2 + η) :
    T ≤ m ∧ 1 < m ∧ m ≤ 3 ∧ q < 1 := by
  have hηbound : η ≤ 1 / 20000 := by linarith
  have hmT : T ≤ m := by linarith [hη, hgap]
  have hm1 : 1 < m := by linarith
  have hm3 : m ≤ 3 := by linarith
  have hq1 : q < 1 := by linarith [hη, hgap, hquarter]
  exact ⟨hmT, hm1, hm3, hq1⟩

namespace ThresholdMarketScale

/-- Exact quarter-gap refinement of the lower-endpoint middle margin. -/
theorem lowerEndpoint_half_eq_middleRevenueFloor_add_gapQuarter
    (s : ThresholdMarketScale) :
    ((s.lowerEndpoint : ℚ) : ℝ) / 2 =
      (2 - 1 / (2 * (s.k : ℝ))) +
        (((s.upperEndpoint : ℚ) : ℝ) -
          ((s.lowerEndpoint : ℚ) : ℝ)) / 4 := by
  have hk : (0 : ℚ) < s.k := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 28032) s.k_lower)
  have hq : s.lowerEndpoint / 2 =
      (2 - 1 / (2 * (s.k : ℚ))) +
        (s.upperEndpoint - s.lowerEndpoint) / 4 := by
    unfold lowerEndpoint upperEndpoint
    field_simp [ne_of_gt hk]
    ring
  simpa only [Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_one,
    Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, Nat.cast_mul,
    Nat.cast_ofNat] using congrArg (fun r : ℚ => (r : ℝ)) hq

/-- The market-specific numerical windows, using the freely chosen
source accuracy coefficient `e≤10⁻⁷`. -/
theorem derivedWindows_of_claimTwo_upperComparisons
    (s : ThresholdMarketScale)
    (e ε P m q ηWindow : ℝ)
    (he : e ≤ 1 / 10000000) (hε : 0 ≤ ε)
    (haccuracy : ε ≤ e / (12 * (s.k : ℝ)) ^ 2)
    (hWindow : ηWindow ≤
      ((s.referenceTolerance : ℚ) : ℝ) +
        25000 * (s.k : ℝ) * ε)
    (hPlo : ((s.lowerEndpoint : ℚ) : ℝ) - ηWindow ≤ P)
    (hPhi : P ≤ ((s.upperEndpoint : ℚ) : ℝ) + ηWindow)
    (hmlo : P / 2 -
      (((s.referenceTolerance : ℚ) : ℝ) +
        25000 * (s.k : ℝ) * ε) ≤ m)
    (hmhi : m ≤ P / 2 +
      (((s.referenceTolerance : ℚ) : ℝ) +
        25000 * (s.k : ℝ) * ε))
    (hqhi : q ≤ m / 2 +
      (((s.referenceTolerance : ℚ) : ℝ) +
        25000 * (s.k : ℝ) * ε)) :
    2 - 1 / (2 * (s.k : ℝ)) ≤ m ∧
      1 < m ∧ m ≤ 3 ∧ q < 1 := by
  have hgap : (0 : ℝ) <
      ((s.upperEndpoint : ℚ) : ℝ) -
        ((s.lowerEndpoint : ℚ) : ℝ) := by
    exact_mod_cast s.endpointGap_pos
  have hk : (1 : ℝ) ≤ (s.k : ℝ) := by
    exact_mod_cast (show 1 ≤ s.k from
      (by decide : 1 ≤ 28032).trans s.k_lower)
  have hgapEq : ((s.upperEndpoint : ℚ) : ℝ) -
      ((s.lowerEndpoint : ℚ) : ℝ) =
        1 / (2 * (s.k : ℝ)) := by
    simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_mul,
      Rat.cast_ofNat, Rat.cast_natCast, Nat.cast_mul, Nat.cast_ofNat] using
      congrArg (fun r : ℚ => (r : ℝ)) s.endpointGap_eq
  have hgaphi : ((s.upperEndpoint : ℚ) : ℝ) -
      ((s.lowerEndpoint : ℚ) : ℝ) ≤ 1 / 2 := by
    rw [hgapEq]
    have hk0 : (0 : ℝ) < (s.k : ℝ) := by linarith
    apply (div_le_iff₀ (by positivity : 0 < 2 * (s.k : ℝ))).2
    linarith
  have hη := s.comparisonTolerance_le_gap_div_tenThousand
    e ε he hε haccuracy
  have hUq : s.upperEndpoint ≤ 4 := by
    unfold upperEndpoint
    have hkq : (0 : ℚ) < s.k := by exact_mod_cast
      (lt_of_lt_of_le (by decide : 0 < 28032) s.k_lower)
    have hfrac : (0 : ℚ) ≤ 1 / (4 * (s.k : ℚ)) := by positivity
    linarith
  have hU : ((s.upperEndpoint : ℚ) : ℝ) ≤ 4 := by
    exact_mod_cast hUq
  have hT : (3 / 2 : ℝ) ≤ 2 - 1 / (2 * (s.k : ℝ)) := by
    have hk0 : (0 : ℝ) < (s.k : ℝ) := by linarith
    have hfrac : 1 / (2 * (s.k : ℝ)) ≤ 1 / 2 := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * (s.k : ℝ))).2
      linarith
    linarith
  have hquarter : ((s.upperEndpoint : ℚ) : ℝ) / 4 +
      (((s.upperEndpoint : ℚ) : ℝ) -
        ((s.lowerEndpoint : ℚ) : ℝ)) / 8 = 1 := by
    rw [hgapEq]
    have hk0 : (0 : ℝ) < (s.k : ℝ) := by linarith
    convert s.upperEndpoint_quarter_gap using 1 <;>
      field_simp [ne_of_gt hk0] <;> ring
  exact claimTwo_derivedWindows_scalar
    (s.lowerEndpoint : ℝ) (s.upperEndpoint : ℝ)
    (2 - 1 / (2 * (s.k : ℝ))) ηWindow
    (((s.referenceTolerance : ℚ) : ℝ) +
      25000 * (s.k : ℝ) * ε) P m q
    hgap hgaphi hη hWindow hU hT hquarter
    s.lowerEndpoint_half_eq_middleRevenueFloor_add_gapQuarter
    hPlo hPhi hmlo hmhi hqhi

/-- The middle-price bounds are available before proving the first
low/middle direction. Setting the dummy low variable to its proposed
ceiling extracts exactly the bounds needed to construct the dear-low dual. -/
theorem middleWindows_of_claimTwo_comparisons
    (s : ThresholdMarketScale)
    (e ε P m ηWindow : ℝ)
    (he : e ≤ 1 / 10000000) (hε : 0 ≤ ε)
    (haccuracy : ε ≤ e / (12 * (s.k : ℝ)) ^ 2)
    (hWindow : ηWindow ≤
      ((s.referenceTolerance : ℚ) : ℝ) +
        25000 * (s.k : ℝ) * ε)
    (hPlo : ((s.lowerEndpoint : ℚ) : ℝ) - ηWindow ≤ P)
    (hPhi : P ≤ ((s.upperEndpoint : ℚ) : ℝ) + ηWindow)
    (hmlo : P / 2 -
      (((s.referenceTolerance : ℚ) : ℝ) +
        25000 * (s.k : ℝ) * ε) ≤ m)
    (hmhi : m ≤ P / 2 +
      (((s.referenceTolerance : ℚ) : ℝ) +
        25000 * (s.k : ℝ) * ε)) :
    2 - 1 / (2 * (s.k : ℝ)) ≤ m ∧ 1 < m ∧ m ≤ 3 := by
  let η : ℝ := ((s.referenceTolerance : ℚ) : ℝ) +
    25000 * (s.k : ℝ) * ε
  have h := s.derivedWindows_of_claimTwo_upperComparisons
    e ε P m (m / 2 + η) ηWindow he hε haccuracy
    hWindow hPlo hPhi hmlo hmhi (by rfl)
  exact ⟨h.1, h.2.1, h.2.2.1⟩

end ThresholdMarketScale
end FairDivision.FE.Hardness
