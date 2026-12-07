import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimThree.HardnessThresholdClaimThreeGlobalDecoder
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoMarketBudgets

/-!
# Numerical Claim 3 hierarchy from two scaled error bounds

At degree at most two, the manuscript's large market populations are
linear in `k`.  The three local-decoder error budgets consequently
follow from a bound on `k² ε` and a bound on `k η`.  This module keeps
those two scale assumptions explicit; a separate source-accuracy lemma
will discharge them for the selected `e` and `r`.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

/-- The strict decoder-switch width is exactly `1/(400k)`. -/
theorem claimThree_switchQuotient_eq
    (s : ThresholdMarketScale) (t : ℝ) :
    t / (((1 : ℝ) / 200) *
      ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ))) =
        t * (400 * (s.k : ℝ)) := by
  have hk : (0 : ℝ) < (s.k : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le
      (by decide : 0 < 28032) s.k_lower)
  have hgap : (s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ) =
      1 / (2 * (s.k : ℝ)) := by
    simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast,
      Rat.cast_one, Rat.cast_ofNat] using congrArg (fun q : ℚ => (q : ℝ)) s.endpointGap_eq
  rw [hgap]
  field_simp [ne_of_gt hk]
  ring

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- All population and degree upper bounds used by the Claim 3 error
calculation, with the lower-role count identified exactly. -/
theorem claimThree_populationBounds
    (hG : G.IsAdmissible) (v : Fin n) :
    (s.lowGoods (G.outNeighbors v).card : ℝ) ≤ 25 * (s.k : ℝ) ∧
    (s.middleGoods (G.outNeighbors v).card : ℝ) ≤ 4 * (s.k : ℝ) ∧
    ((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ) ≤
      112 * (s.k : ℝ) ∧
    ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) ≤
      8 * (s.k : ℝ) ∧
    ((s.targetRolePayersFin G
      (fun r => r = .lower v)).card : ℝ) ≤ 257 ∧
    ((G.outNeighbors v).card : ℝ) ≤ 2 ∧
    ((G.inNeighbors v).card : ℝ) ≤ 2 := by
  have ho : (G.outNeighbors v).card ≤ 2 := (hG.2.2 v).2
  have hi : (G.inNeighbors v).card ≤ 2 := hG.2.1 v
  have hko : s.k * (G.outNeighbors v).card ≤ 2 * s.k := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      Nat.mul_le_mul_left s.k ho
  have hko12 : 12 * s.k * (G.outNeighbors v).card ≤
      24 * s.k := by
    calc
      12 * s.k * (G.outNeighbors v).card =
          12 * (s.k * (G.outNeighbors v).card) := by ring
      _ ≤ 12 * (2 * s.k) := Nat.mul_le_mul_left 12 hko
      _ = 24 * s.k := by ring
  have hko2 : 2 * s.k * (G.outNeighbors v).card ≤
      4 * s.k := by
    calc
      2 * s.k * (G.outNeighbors v).card =
          2 * (s.k * (G.outNeighbors v).card) := by ring
      _ ≤ 2 * (2 * s.k) := Nat.mul_le_mul_left 2 hko
      _ = 4 * s.k := by ring
  have hL : s.lowGoods (G.outNeighbors v).card ≤ 25 * s.k := by
    unfold lowGoods
    have hk := s.k_lower
    omega
  have hM : s.middleGoods (G.outNeighbors v).card ≤ 4 * s.k := by
    unfold middleGoods
    omega
  have hF := s.floorBuyerCount_le_oneHundredTwelveScale G hG v
  have hU := s.upperBuyerCount_le_eightScale G hG v
  have hb : (s.targetRolePayersFin G
      (fun r => r = .lower v)).card ≤ 257 := by
    rw [s.targetRolePayersFin_lower_card G v]
    unfold lowerLinks
    omega
  exact ⟨by exact_mod_cast hL,
    by exact_mod_cast hM,
    by exact_mod_cast hF,
    by exact_mod_cast hU,
    by exact_mod_cast hb,
    by exact_mod_cast ho,
    by exact_mod_cast hi⟩

/-- With `k²ε≤10⁻¹⁰` and `kη≤10⁻⁶`, the actual wire error is
small on the local threshold scale. -/
theorem claimThree_wireError_bound_of_scaledErrors
    (hG : G.IsAdmissible) (v : Fin n) (ε : ℝ)
    (hε : 0 ≤ ε)
    (hη0 : 0 ≤ s.claimThreeComparisonTolerance ε)
    (hscaledε : (s.k : ℝ) ^ 2 * ε ≤ 1 / 10000000000)
    (hscaledη : (s.k : ℝ) *
      s.claimThreeComparisonTolerance ε ≤ 1 / 1000000) :
    s.claimThreeWireError G ε v ≤ 3 / 10000 := by
  let k : ℝ := s.k
  let η : ℝ := s.claimThreeComparisonTolerance ε
  have hk : (1 : ℝ) ≤ k := by
    dsimp [k]
    exact_mod_cast (show 1 ≤ s.k from
      (by decide : 1 ≤ 28032).trans s.k_lower)
  have hk0 : 0 ≤ k := by linarith
  have hκε : k * ε ≤ k ^ 2 * ε := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (by linarith : 0 ≤ k - 1))
      (mul_nonneg hk0 hε)]
  have hcount := s.claimThree_populationBounds G hG v
  have hout : ((G.outNeighbors v).card : ℝ) ≤ 2 := hcount.2.2.2.2.2.1
  have hin : ((G.inNeighbors v).card : ℝ) ≤ 2 := hcount.2.2.2.2.2.2
  have hη : 0 ≤ η := hη0
  have hA0 : 0 ≤ (12 * k) * (35 * ε + 6 * η) :=
    mul_nonneg (by positivity) (by nlinarith [hε, hη])
  have hB0 : 0 ≤ (12 * k) * (25 * ε + 6 * η) :=
    mul_nonneg (by positivity) (by nlinarith [hε, hη])
  have hAo := mul_le_mul_of_nonneg_right hout hA0
  have hBi := mul_le_mul_of_nonneg_right hin hB0
  have hboundLocal :
      ((G.outNeighbors v).card : ℝ) *
          ((12 * k) * (35 * ε + 6 * η)) +
        ((G.inNeighbors v).card : ℝ) *
          ((12 * k) * (25 * ε + 6 * η)) ≤
        1440 * k * ε + 288 * k * η := by
    nlinarith [hAo, hBi]
  have hbound : s.claimThreeWireError G ε v ≤
      1440 * k * ε + 288 * k * η := by
    simpa only [claimThreeWireError, wireMultiplicity,
      Nat.cast_mul, Nat.cast_ofNat, k, η,
      claimThreeComparisonTolerance] using hboundLocal
  change s.claimThreeWireError G ε v ≤
    1440 * (s.k : ℝ) * ε +
      288 * (s.k : ℝ) * s.claimThreeComparisonTolerance ε at hbound
  change (s.k : ℝ) * ε ≤ (s.k : ℝ) ^ 2 * ε at hκε
  nlinarith [hbound, hκε, hscaledε, hscaledη]

/-- The three exact inequalities required by the all-vertex Claim 3
decoder follow from the same two scaled-error bounds. -/
theorem claimThree_numericalHierarchy_of_scaledErrors
    (hG : G.IsAdmissible) (v : Fin n) (ε : ℝ)
    (hε : 0 ≤ ε)
    (hη0 : 0 ≤ s.claimThreeComparisonTolerance ε)
    (hscaledε : (s.k : ℝ) ^ 2 * ε ≤ 1 / 10000000000)
    (hscaledη : (s.k : ℝ) *
      s.claimThreeComparisonTolerance ε ≤ 1 / 1000000) :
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
  let k : ℝ := s.k
  let η : ℝ := s.claimThreeComparisonTolerance ε
  let L : ℝ := s.lowGoods (G.outNeighbors v).card
  let M : ℝ := s.middleGoods (G.outNeighbors v).card
  let F : ℝ := (s.buyerSetFin G (s.floorBuyerSet G v)).card
  let U : ℝ := (s.buyerSetFin G (s.upperBuyerSet G v)).card
  let b : ℝ := (s.targetRolePayersFin G
    (fun r => r = .lower v)).card
  have hcount := s.claimThree_populationBounds G hG v
  have hL : L ≤ 25 * k := hcount.1
  have hM : M ≤ 4 * k := hcount.2.1
  have hF : F ≤ 112 * k := hcount.2.2.1
  have hU : U ≤ 8 * k := hcount.2.2.2.1
  have hb : b ≤ 257 := hcount.2.2.2.2.1
  have hk : (1 : ℝ) ≤ k := by
    dsimp [k]
    exact_mod_cast (show 1 ≤ s.k from
      (by decide : 1 ≤ 28032).trans s.k_lower)
  have hk0 : 0 ≤ k := by linarith
  have hη : 0 ≤ η := hη0
  have hκε : k * ε ≤ k ^ 2 * ε := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (by linarith : 0 ≤ k - 1))
      (mul_nonneg hk0 hε)]
  have hLη : L * η ≤ 25 * k * η :=
    mul_le_mul_of_nonneg_right hL hη
  have hMη : M * η ≤ 4 * k * η :=
    mul_le_mul_of_nonneg_right hM hη
  have hFεk : F * ε * k ≤ 112 * k ^ 2 * ε := by
    have h := mul_le_mul_of_nonneg_right hF
      (mul_nonneg hε hk0)
    nlinarith [h]
  have hUεk : U * ε * k ≤ 8 * k ^ 2 * ε := by
    have h := mul_le_mul_of_nonneg_right hU
      (mul_nonneg hε hk0)
    nlinarith [h]
  have hUε : U * ε ≤ 8 * k * ε :=
    mul_le_mul_of_nonneg_right hU hε
  have hbε : b * ε ≤ 257 * ε :=
    mul_le_mul_of_nonneg_right hb hε
  have hεle : ε ≤ k * ε := by
    nlinarith [mul_nonneg
      (sub_nonneg.mpr (by linarith : 0 ≤ k - 1)) hε]
  have hεscale : ε ≤ k ^ 2 * ε :=
    hεle.trans hκε
  have hW := s.claimThree_wireError_bound_of_scaledErrors
    G hG v ε hε hη0 hscaledε hscaledη
  rw [s.claimThree_switchQuotient_eq
    (64 * ε * 3 * F),
    s.claimThree_switchQuotient_eq
      (120 * ε * U)]
  change
    2 * (((L * (3 * η / 2) + M * η +
        s.claimThreeWireError G ε v) / 2 + 1 / 4000)) <
        (1 : ℝ) / 200 ∧
      (64 * ε * 3 * F) * (400 * k) + U * ε +
        6 * b * ε ≤ (1 : ℝ) / 200 ∧
      5 * U * ε + (120 * ε * U) * (400 * k) +
        6 * b * ε ≤ (1 : ℝ) / 200
  change k ^ 2 * ε ≤ 1 / 10000000000 at hscaledε
  change k * η ≤ 1 / 1000000 at hscaledη
  constructor
  · nlinarith [hLη, hMη, hW, hscaledη]
  constructor
  · nlinarith [hFεk, hUε, hbε, hεscale, hscaledε]
  · nlinarith [hUεk, hUε, hbε, hεscale, hscaledε]

end ThresholdMarketScale
end FairDivision.FE.Hardness
