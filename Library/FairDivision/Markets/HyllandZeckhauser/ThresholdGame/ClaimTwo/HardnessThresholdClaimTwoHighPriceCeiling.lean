import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoWireHighCap

/-!
# Quantitative Claim 2 high-price ceiling

The actual incoming-wire payment estimate gives a high-price cap with a
population-error term. This module absorbs that term under an explicit
`k ε ≤ 1/10000` hierarchy, yielding the `P ≤ 21/5` window used by the
named middle-buyer spending cap. The manuscript's final parameter choice
still needs to be connected to this concrete hierarchy.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The numerical absorption at the end of the actual-market high-price
comparison. The separate population term is the number of upper buyers
times the approximation error. -/
theorem highPrice_le_twentyOneFifths_of_additiveCap
    (P U η ε t : ℝ)
    (hU : U ≤ 4) (hη : η ≤ 1 / 10)
    (hε : 0 ≤ ε) (hεhi : ε ≤ 1 / 10000)
    (ht : t ≤ 8 / 10000)
    (hcap : P ≤ U + η + (U + η) * ε + 84 * t) :
    P ≤ 21 / 5 := by
  have hsum : U + η ≤ 41 / 10 := by linarith
  have hprod := mul_le_mul_of_nonneg_right hsum hε
  have hprodhi : (41 / 10 : ℝ) * ε ≤ (41 / 10) * (1 / 10000) := by
    exact mul_le_mul_of_nonneg_left hεhi (by norm_num)
  linarith

/-- The actual incoming-wire comparison yields the sharper high-price
window required by the named upper-buyer middle-payment estimate. The
extra quantitative premise is stated explicitly until it is derived from
the manuscript's global approximation-parameter choice. -/
theorem upperBuyerFin_highPrice_le_twentyOneFifths_of_incomingWires
    (hG : G.IsAdmissible) (v : Fin n)
    (ε P rF rU δ : ℝ) (q : Fin n → ℝ)
    (hε : 0 ≤ ε) (hεhi : ε ≤ 1 / 100)
    (hP : 7 / 2 ≤ P)
    (hδ : δ = 3 / (16 * (s.k : ℝ)))
    (hsmall : (s.k : ℝ) * ε ≤ 1 / 10000)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceH : ∀ g ∈ s.goodSetFin G hG
      (s.highGoodSet G v), p g = P)
    (hpriceF : ∀ g ∈ s.goodSetFin G hG
      (s.floorReferenceGoodSet G v), p g = rF)
    (hpriceU : ∀ g ∈ s.goodSetFin G hG
      (s.upperReferenceGoodSet G v), p g = rU)
    (hpriceL : ∀ u ∈ G.inNeighbors v,
      ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G u), p g = q u)
    (hqhi : ∀ u ∈ G.inNeighbors v, q u ≤ 11 / 10)
    (hqlower : ∀ u ∈ G.inNeighbors v,
      1 - δ - 59 * ε ≤ q u) :
    P ≤ 21 / 5 := by
  have hwireSmall : (s.k : ℝ) * ε ≤ 1 / 2000 := by linarith
  have hcap := (s.upperBuyerFin_highPrice_cap_of_incomingWires
    G hG v ε P rF rU δ q hε hεhi hP hδ hwireSmall x p hHZ
    hpriceH hpriceF hpriceU hpriceL hqhi hqlower).2
  have hUq : s.upperEndpoint ≤ 4 := by
    unfold upperEndpoint
    have hk : (0 : ℚ) < s.k := by exact_mod_cast
      (lt_of_lt_of_le (by decide : 0 < 28032) s.k_lower)
    have hfrac : (0 : ℚ) ≤ 1 / (4 * (s.k : ℚ)) := by positivity
    linarith
  have hU : (s.upperEndpoint : ℝ) ≤ 4 := by exact_mod_cast hUq
  have hηq := (s.floor_referenceTolerance_window).2
  have hη : (s.referenceTolerance : ℝ) ≤ 1 / 10 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).2 hηq
  have hdeg : (G.outNeighbors v).card ≤ 2 := (hG.2.2 v).2
  have hprod := Nat.mul_le_mul_left (4 * s.k) hdeg
  have hcard : (s.buyerSetFin G (s.upperBuyerSet G v)).card ≤
      8 * s.k := by
    rw [s.buyerSetFin_card G, s.upperBuyerSet_card G v]
    unfold upperBuyers
    omega
  have hcardR :
      (((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ)) ≤
        8 * (s.k : ℝ) := by exact_mod_cast hcard
  have ht := mul_le_mul_of_nonneg_right hcardR hε
  have htBound :
      ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) * ε ≤
        8 / 10000 := by
    calc
      ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) * ε ≤
          (8 * (s.k : ℝ)) * ε := ht
      _ = 8 * ((s.k : ℝ) * ε) := mul_assoc _ _ _
      _ ≤ 8 * (1 / 10000) :=
        mul_le_mul_of_nonneg_left hsmall (by norm_num)
      _ = 8 / 10000 := by norm_num
  have hkNat : 1 ≤ s.k :=
    (by decide : 1 ≤ 28032).trans s.k_lower
  have hkR : (1 : ℝ) ≤ (s.k : ℝ) := by exact_mod_cast hkNat
  have hεtiny : ε ≤ 1 / 10000 := by
    calc
      ε = 1 * ε := (one_mul ε).symm
      _ ≤ (s.k : ℝ) * ε := mul_le_mul_of_nonneg_right hkR hε
      _ ≤ 1 / 10000 := hsmall
  exact highPrice_le_twentyOneFifths_of_additiveCap
    P (s.upperEndpoint : ℝ) (s.referenceTolerance : ℝ) ε
    (((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) * ε)
    hU hη hε hεtiny htBound hcap

end ThresholdMarketScale
end FairDivision.FE.Hardness
