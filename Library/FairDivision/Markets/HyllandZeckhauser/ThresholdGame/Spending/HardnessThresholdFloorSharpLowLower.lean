import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdFloorClaimOneLower

/-!
# Sharp Claim 1 low-price lower bound for Claim 2

The coarse `19/10 ≤ r_F` reference window is insufficient for the
incoming-wire benchmark. The manuscript's nominal reference inequality
retains the `3/(4k)` endpoint displacement. Combining it with the
floor-buyer average estimate yields exactly the `59ε` low-price error
needed by the actual Claim 2 wire row.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Division-free numerical transport: the nominal anchor inequality
and the floor average bound together preserve the `1/k` term. -/
theorem sharpLowPrice_of_nominalReference
    (L ε r q : ℝ)
    (hL0 : 0 ≤ L) (hLhi : L ≤ 4)
    (hε : 0 ≤ ε) (hr0 : 0 ≤ r) (hrhi : r ≤ 21 / 10)
    (hnom : L / 2 ≤ r * (1 + (L / 2) * ε))
    (hq : r / 2 - 56 * ε ≤ q) :
    L / 4 - 59 * ε ≤ q := by
  have hprod : r * (L / 2) ≤ 21 / 5 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hrhi) hL0]
  have hprodε := mul_le_mul_of_nonneg_right hprod hε
  nlinarith [hprodε]

/-- An actual low good's price satisfies the sharp Claim 1 lower window
required by the incoming-wire Claim 2 benchmark. -/
theorem floorBuyerFin_lowPrice_ge_one_sub_delta_sub_59eps
    (hG : G.IsAdmissible) (v : Fin n)
    (i gL gM : Fin (s.marketSize G))
    (hi : i ∈ s.buyerSetFin G (s.floorBuyerSet G v))
    (hgL : gL ∈ s.goodSetFin G hG (s.lowGoodSet G v))
    (hgM : gM ∈ s.goodSetFin G hG (s.middleGoodSet G v))
    (ε r : ℝ) (hε : 0 ≤ ε) (hεhi : ε ≤ 1 / 100)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceR : ∀ g ∈ s.goodSetFin G hG
      (s.floorReferenceGoodSet G v), p g = r) :
    1 - 3 / (16 * (s.k : ℝ)) - 59 * ε ≤ p gL := by
  have hwindow := s.floorBuyerFin_referenceWindow_and_targetLower_of_uniform
    G hG v i gL gM hi hgL hgM ε r hε hεhi x p hHZ hpriceR
  have hnom := s.floorReferencePrice_nominalLower_of_uniform
    G hG v ε r (by linarith) x p hHZ hpriceR
  have hLq := s.floor_lowerEndpoint_window
  have hL0 : (0 : ℝ) ≤ (s.lowerEndpoint : ℝ) := by
    have h := hLq.1
    exact_mod_cast (show (0 : ℚ) ≤ s.lowerEndpoint by linarith)
  have hLhi : (s.lowerEndpoint : ℝ) ≤ 4 := by
    exact_mod_cast hLq.2
  have hr0 : 0 ≤ r := by linarith [hwindow.1]
  have hsharp := sharpLowPrice_of_nominalReference
    (s.lowerEndpoint : ℝ) ε r (p gL)
    hL0 hLhi hε hr0 hwindow.2.1 hnom hwindow.2.2.1
  have hk0 : (s.k : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le
      (by decide : 0 < 28032) s.k_lower))
  have hLidQ : s.lowerEndpoint / 4 =
      1 - 3 / (16 * (s.k : ℚ)) := by
    unfold lowerEndpoint
    field_simp [hk0]
    ring
  have hLid : (s.lowerEndpoint : ℝ) / 4 =
      1 - 3 / (16 * (s.k : ℝ)) := by
    have hcast := congrArg (fun a : ℚ => (a : ℝ)) hLidQ
    simpa only [Rat.cast_div, Rat.cast_sub, Rat.cast_mul,
      Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast] using hcast
  rw [hLid] at hsharp
  exact hsharp

end ThresholdMarketScale
end FairDivision.FE.Hardness
