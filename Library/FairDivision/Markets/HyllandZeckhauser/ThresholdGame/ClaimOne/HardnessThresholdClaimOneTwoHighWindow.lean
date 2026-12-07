import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Switches.HardnessThresholdEffectiveHighWindow
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoWireHighCap
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimOne.HardnessThresholdClaimOneLowWindowComplete

/-!
# The actual Claim 1/2 high-price window

The Claim 1 lower bound itself supplies the `7/2` high-price premise of the
Claim 2 incoming-wire cap. Hence there is no independent high-price floor
assumption in the combined market statement. The low-price window for each
incoming wire is retained as a separate Claim 1 input; the second theorem
below obtains it from actual floor-buyer rows and named role witnesses.

The tolerance in the result is the effective tolerance
`referenceTolerance + 677 k epsilon`.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The two asymmetric market price bounds imply one common interval. The
wire low-price hypotheses are exactly those needed by Claim 2, while the
`7/2` high-price premise is derived from Claim 1. -/
theorem upperBuyerFin_effectiveHighPrice_window_of_market
    (hG : G.IsAdmissible) (v : Fin n)
    (e ε rF rU m P : ℝ) (q : Fin n → ℝ)
    (he : e ≤ 1) (hε : 0 < ε)
    (haccuracy : ε ≤ e / (12 * (s.k : ℝ)) ^ 2)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceF : ∀ g ∈ s.goodSetFin G hG
      (s.floorReferenceGoodSet G v), p g = rF)
    (hpriceU : ∀ g ∈ s.goodSetFin G hG
      (s.upperReferenceGoodSet G v), p g = rU)
    (hpriceM : ∀ g ∈ s.goodSetFin G hG
      (s.middleGoodSet G v), p g = m)
    (hpriceH : ∀ g ∈ s.goodSetFin G hG
      (s.highGoodSet G v), p g = P)
    (hpriceL : ∀ u ∈ G.inNeighbors v,
      ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G u), p g = q u)
    (hm : rF - 64 * ε ≤ m)
    (hqhi : ∀ u ∈ G.inNeighbors v, q u ≤ 11 / 10)
    (hqlower : ∀ u ∈ G.inNeighbors v,
      1 - 3 / (16 * (s.k : ℝ)) - 59 * ε ≤ q u) :
    ((s.lowerEndpoint : ℚ) : ℝ) -
        (((s.referenceTolerance : ℚ) : ℝ) + 677 * (s.k : ℝ) * ε) ≤ P ∧
      P ≤ ((s.upperEndpoint : ℚ) : ℝ) +
        (((s.referenceTolerance : ℚ) : ℝ) + 677 * (s.k : ℝ) * ε) := by
  have hε0 : 0 ≤ ε := le_of_lt hε
  have hsmall := s.scale_mul_error_le_oneTenThousand_of_source_accuracy
    e ε he hε0 haccuracy
  have hεhi : ε ≤ 1 / 100 := by
    have hk : (1 : ℝ) ≤ (s.k : ℝ) := by
      exact_mod_cast (show 1 ≤ s.k from
        (by decide : 1 ≤ 28032).trans s.k_lower)
    nlinarith [hsmall]
  have hrF := (s.floorReferencePrice_window_of_uniform
    G hG v ε rF hε0 hεhi x p hHZ hpriceF)
  have hlower := s.upperBuyerFin_highPrice_ge_twiceFloor_sub_scaleError
    G hG v e ε rF rU m P he hε haccuracy x p hHZ
    hpriceF hpriceU hpriceM hpriceH hm
  have hP : 7 / 2 ≤ P := by
    linarith [hrF.1, hsmall]
  have hwireSmall : (s.k : ℝ) * ε ≤ 1 / 2000 := by
    linarith [hsmall]
  have hcap := (s.upperBuyerFin_highPrice_cap_of_incomingWires
    G hG v ε P rF rU (3 / (16 * (s.k : ℝ))) q
    hε0 hεhi hP rfl hwireSmall x p hHZ
    hpriceH hpriceF hpriceU hpriceL hqhi hqlower).2
  have hnominal := s.floorReferencePrice_nominalLower_of_uniform
    G hG v ε rF (by linarith : ε ≤ 1 / 12)
    x p hHZ hpriceF
  have hLq := s.floor_lowerEndpoint_window
  have hηq := s.floor_referenceTolerance_window
  have hLlo : (39 / 10 : ℝ) ≤ (s.lowerEndpoint : ℝ) := by
    have hcast := (Rat.cast_le (K := ℝ)).2 hLq.1
    simpa only [Rat.cast_div, Rat.cast_ofNat] using hcast
  have hLhi : (s.lowerEndpoint : ℝ) ≤ 4 := by
    exact_mod_cast hLq.2
  have hη0 : (0 : ℝ) ≤ (s.referenceTolerance : ℝ) := by
    exact_mod_cast hηq.1
  have hηhi : (s.referenceTolerance : ℝ) ≤ 1 / 10 := by
    have hcast := (Rat.cast_le (K := ℝ)).2 hηq.2
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hcast
  have hUq : s.upperEndpoint ≤ 4 := by
    unfold upperEndpoint
    have hk : (0 : ℚ) < (s.k : ℚ) := by
      exact_mod_cast (lt_of_lt_of_le
        (by decide : 0 < 28032) s.k_lower)
    have hfrac : (0 : ℚ) ≤ 1 / (4 * (s.k : ℚ)) := by positivity
    linarith
  have hUhi : (s.upperEndpoint : ℝ) ≤ 4 := by
    exact_mod_cast hUq
  have hdeg : (G.outNeighbors v).card ≤ 2 := (hG.2.2 v).2
  have hprod := Nat.mul_le_mul_left (4 * s.k) hdeg
  have hcard : (s.buyerSetFin G (s.upperBuyerSet G v)).card ≤
      8 * s.k := by
    rw [s.buyerSetFin_card G, s.upperBuyerSet_card G v]
    unfold upperBuyers
    omega
  have hcardR :
      ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) ≤
        8 * (s.k : ℝ) := by exact_mod_cast hcard
  have hk : (1 : ℝ) ≤ (s.k : ℝ) := by
    exact_mod_cast (show 1 ≤ s.k from
      (by decide : 1 ≤ 28032).trans s.k_lower)
  exact effectiveHighWindow_of_claimOneTwo
    (s.k : ℝ)
    ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ)
    (s.lowerEndpoint : ℝ) (s.upperEndpoint : ℝ)
    (s.referenceTolerance : ℝ) ε rF P
    hk hε0 hLlo hLhi hUhi hη0 hηhi hrF.2 hcardR
    hnominal hlower (by simpa only [mul_assoc] using hcap)

/-- The three named rows needed for the Claim 1 low-price estimate
exist at every admissible threshold vertex. -/
theorem floorRow_named_witness
    (hG : G.IsAdmissible) (u : Fin n) :
    ∃ i gL gM : Fin (s.marketSize G),
      i ∈ s.buyerSetFin G (s.floorBuyerSet G u) ∧
      gL ∈ s.goodSetFin G hG (s.lowGoodSet G u) ∧
      gM ∈ s.goodSetFin G hG (s.middleGoodSet G u) := by
    obtain ⟨i, hi⟩ := s.floorBuyerFin_population_nonempty G hG u
    have hlow : (s.lowGoodSet G u).Nonempty := by
      apply Finset.card_pos.mp
      rw [s.lowGoodSet_card G u]
      unfold lowGoods
      omega
    have hmiddle : (s.middleGoodSet G u).Nonempty := by
      apply Finset.card_pos.mp
      rw [s.middleGoodSet_card G u]
      have hout : 1 ≤ (G.outNeighbors u).card := (hG.2.2 u).1
      have hko : 28032 ≤ s.k * (G.outNeighbors u).card := by
        apply s.k_lower.trans
        simpa using Nat.mul_le_mul_left s.k hout
      unfold middleGoods
      simp only [mul_assoc]
      omega
    have hlowFin : (s.goodSetFin G hG (s.lowGoodSet G u)).Nonempty := by
      apply Finset.card_pos.mp
      rw [s.goodSetFin_card G hG (s.lowGoodSet G u)]
      exact Finset.card_pos.mpr hlow
    have hmiddleFin :
        (s.goodSetFin G hG (s.middleGoodSet G u)).Nonempty := by
      apply Finset.card_pos.mp
      rw [s.goodSetFin_card G hG (s.middleGoodSet G u)]
      exact Finset.card_pos.mpr hmiddle
    obtain ⟨gL, hgL⟩ := hlowFin
    obtain ⟨gM, hgM⟩ := hmiddleFin
    exact ⟨i, gL, gM, hi, hgL, hgM⟩

/-- The low-price premises above follow from one actual floor buyer and
one low and middle good for every incoming source. These witnesses are
finite named market roles, not a new numerical market hypothesis. -/
theorem upperBuyerFin_effectiveHighPrice_window_of_floorRows
    (hG : G.IsAdmissible) (v : Fin n)
    (e ε rF rU m P : ℝ) (q rFwire : Fin n → ℝ)
    (he : e ≤ 1) (hε : 0 < ε)
    (haccuracy : ε ≤ e / (12 * (s.k : ℝ)) ^ 2)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceF : ∀ g ∈ s.goodSetFin G hG
      (s.floorReferenceGoodSet G v), p g = rF)
    (hpriceU : ∀ g ∈ s.goodSetFin G hG
      (s.upperReferenceGoodSet G v), p g = rU)
    (hpriceM : ∀ g ∈ s.goodSetFin G hG
      (s.middleGoodSet G v), p g = m)
    (hpriceH : ∀ g ∈ s.goodSetFin G hG
      (s.highGoodSet G v), p g = P)
    (hpriceL : ∀ u ∈ G.inNeighbors v,
      ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G u), p g = q u)
    (hpriceFwire : ∀ u ∈ G.inNeighbors v,
      ∀ g ∈ s.goodSetFin G hG (s.floorReferenceGoodSet G u),
        p g = rFwire u)
    (hm : rF - 64 * ε ≤ m) :
    ((s.lowerEndpoint : ℚ) : ℝ) -
        (((s.referenceTolerance : ℚ) : ℝ) + 677 * (s.k : ℝ) * ε) ≤ P ∧
      P ≤ ((s.upperEndpoint : ℚ) : ℝ) +
        (((s.referenceTolerance : ℚ) : ℝ) + 677 * (s.k : ℝ) * ε) := by
  have hε0 : 0 ≤ ε := le_of_lt hε
  have hwitness : ∀ u ∈ G.inNeighbors v,
      ∃ i gL gM : Fin (s.marketSize G),
        i ∈ s.buyerSetFin G (s.floorBuyerSet G u) ∧
        gL ∈ s.goodSetFin G hG (s.lowGoodSet G u) ∧
        gM ∈ s.goodSetFin G hG (s.middleGoodSet G u) := by
    intro u _
    exact s.floorRow_named_witness G hG u
  have hq : ∀ u ∈ G.inNeighbors v,
      1 - 3 / (16 * (s.k : ℝ)) - 59 * ε ≤ q u ∧
        q u ≤ 11 / 10 := by
    intro u hu
    obtain ⟨i, gL, gM, hi, hgL, hgM⟩ := hwitness u hu
    exact s.floorBuyerFin_lowPrice_window_of_source_accuracy
      G hG u i gL gM hi hgL hgM e ε (q u) (rFwire u)
      he hε0 haccuracy x p hHZ (hpriceFwire u hu)
      (hpriceL u hu)
  exact s.upperBuyerFin_effectiveHighPrice_window_of_market
    G hG v e ε rF rU m P q he hε haccuracy x p hHZ
    hpriceF hpriceU hpriceM hpriceH hpriceL hm
    (fun u hu => (hq u hu).2) (fun u hu => (hq u hu).1)

end ThresholdMarketScale
end FairDivision.FE.Hardness
