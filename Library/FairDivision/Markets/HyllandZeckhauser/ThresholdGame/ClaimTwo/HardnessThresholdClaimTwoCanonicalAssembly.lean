import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimThree.HardnessThresholdClaimThreeNormalizedFinal
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoMarketAssembly
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoHighBuyerPayment

/-!
# Sharp Claim 2 comparisons at the canonical group prices

This file connects the actual Claim 1 market windows to the local Claim 2
comparison chain for every graph vertex. It uses the same group-minimum
normalization as the final Claim 3 decoder and the manuscript's high-good
clearing argument for the positive high payment. The last theorem then
passes the market answer through the threshold gadget to a Pure-Circuit
solution.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The two sharp Claim 2 comparisons for every vertex of the actual
restricted-HZ market, at exactly the prices selected by Claim 3's
normalized decoder. -/
theorem claimTwo_canonicalComparisons_of_restrictedHZ
    (hG : G.IsAdmissible)
    (e ε : ℝ) (he : e ≤ 1 / 1000000000000)
    (hε : 0 < ε)
    (haccuracy : ε ≤ e / (12 * (s.k : ℝ)) ^ 2)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p) :
    (∀ v : Fin n,
      |s.claimThreeLowPrice G hG p v -
        s.claimThreeMiddlePrice G hG p v / 2| ≤
          s.claimThreeComparisonTolerance ε) ∧
    (∀ v : Fin n,
      |s.claimThreeMiddlePrice G hG p v -
        s.highGroupMinimumPrice G hG p v / 2| ≤
          s.claimThreeComparisonTolerance ε) := by
  classical
  let p' := hzGroupMinimumPrice (s.marketGoodGroupTag G hG) p
  let q : Fin n → ℝ := s.claimThreeLowPrice G hG p
  let m : Fin n → ℝ := s.claimThreeMiddlePrice G hG p
  let rF : Fin n → ℝ := fun v =>
    Classical.choose (s.floorReferenceGroup_minPrice_uniform G hG v p)
  let rU : Fin n → ℝ := fun v =>
    Classical.choose (s.upperReferenceGroup_minPrice_uniform G hG v p)
  have hε0 : 0 ≤ ε := le_of_lt hε
  have he1 : e ≤ 1 := by linarith
  have he7 : e ≤ 1 / 10000000 := by linarith
  have he6 : e ≤ 1 / 1000000 := by linarith
  have hscaled := s.scale_mul_error_le_oneMillion_of_source_accuracy
    e ε he1 hε0 haccuracy
  have hεhi : ε ≤ 1 / 100 := by
    have hk : (1 : ℝ) ≤ (s.k : ℝ) := by
      exact_mod_cast (show 1 ≤ s.k from
        (by decide : 1 ≤ 28032).trans s.k_lower)
    nlinarith [hscaled]
  have hHZ' : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p' :=
    s.restrictedHZ_of_marketGroupMinimumPrice G hG ε x p hHZ
  have hpriceF (u : Fin n) : ∀ g ∈
      s.goodSetFin G hG (s.floorReferenceGoodSet G u),
        p' g = rF u := by
    intro g hg
    exact Classical.choose_spec
      (s.floorReferenceGroup_minPrice_uniform G hG u p) g hg
  have hpriceL (u : Fin n) : ∀ g ∈
      s.goodSetFin G hG (s.lowGoodSet G u), p' g = q u := by
    intro g hg
    exact Classical.choose_spec
      (s.lowGroup_minPrice_uniform G hG u p) g hg
  have hpriceM (u : Fin n) : ∀ g ∈
      s.goodSetFin G hG (s.middleGoodSet G u), p' g = m u := by
    intro g hg
    exact Classical.choose_spec
      (s.middleGroup_minPrice_uniform G hG u p) g hg
  have hpriceU (u : Fin n) : ∀ g ∈
      s.goodSetFin G hG (s.upperReferenceGoodSet G u),
        p' g = rU u := by
    intro g hg
    exact Classical.choose_spec
      (s.upperReferenceGroup_minPrice_uniform G hG u p) g hg
  have hqWindow (u : Fin n) :
      1 - 3 / (16 * (s.k : ℝ)) - 59 * ε ≤ q u ∧
        q u ≤ 11 / 10 := by
    obtain ⟨i, gL, gM, hi, hgL, hgM⟩ :=
      s.floorRow_named_witness G hG u
    exact s.floorBuyerFin_lowPrice_window_of_source_accuracy
      G hG u i gL gM hi hgL hgM e ε (q u) (rF u)
      he1 hε0 haccuracy x p' hHZ' (hpriceF u) (hpriceL u)
  have hcomparisons (v : Fin n) :
      |m v - s.highGroupMinimumPrice G hG p v / 2| ≤
        s.claimThreeComparisonTolerance ε ∧
      |q v - m v / 2| ≤
        s.claimThreeComparisonTolerance ε := by
    let P : ℝ := s.highGroupMinimumPrice G hG p' v
    obtain ⟨P', hpriceH'⟩ := s.highGroup_minPrice_uniform
      G hG v p
    have hrepTyped :
        s.highGoodRepresentative G v ∈ s.highGoodSet G v := by
      apply (s.mem_highGoodSet_iff_goodRole G v _).2
      rfl
    have hrepFin :
        (s.goodEquivFin G hG) (s.highGoodRepresentative G v) ∈
          s.goodSetFin G hG (s.highGoodSet G v) := by
      apply (s.mem_goodSetFin_iff G hG (s.highGoodSet G v) _).2
      simpa using hrepTyped
    have hP' : P = P' := by
      have hP0 : s.highGroupMinimumPrice G hG p v = P' := by
        simpa [highGroupMinimumPrice, p'] using
          hpriceH' ((s.goodEquivFin G hG)
            (s.highGoodRepresentative G v)) hrepFin
      dsimp [P]
      rw [s.highGroupMinimumPrice_equalized_idempotent G hG p v]
      exact hP0
    have hpriceH : ∀ g ∈
        s.goodSetFin G hG (s.highGoodSet G v), p' g = P := by
      intro g hg
      exact (hpriceH' g hg).trans hP'.symm
    have hPsmall := s.highGroupMinimumPrice_smallWindow_of_restrictedHZ
      G hG v e ε he6 hε haccuracy x p' hHZ'
    have hPmin : (7 / 2 : ℝ) ≤ P := hPsmall.2.2.1
    have hPwindow := s.highGroupMinimumPrice_effectiveWindow_of_restrictedHZ
      G hG v e ε he1 hε haccuracy x p' hHZ'
    have hPmax : P ≤ 21 / 5 :=
      s.upperBuyerFin_highPrice_le_twentyOneFifths_of_source_accuracy
        G hG v e ε P (rF v) (rU v)
        (3 / (16 * (s.k : ℝ))) q he1 hε0 haccuracy
        hPmin rfl x p' hHZ' hpriceH (hpriceF v) (hpriceU v)
        (fun u _ => hpriceL u)
        (fun u _ => (hqWindow u).2)
        (fun u _ => (hqWindow u).1)
    obtain ⟨iF, gL, gM, hiF, hgL, hgM⟩ :=
      s.floorRow_named_witness G hG v
    obtain ⟨gR, hgR⟩ := s.floorBuyerFin_reference_nonempty G hG v
    have hfloorRows := s.floorBuyerFin_referenceWindow_and_targetLower_of_uniform
      G hG v iF gL gM hiF hgL hgM ε (rF v)
      hε0 hεhi x p' hHZ' (hpriceF v)
    have hmFloor : rF v - 64 * ε ≤ m v := by
      calc
        rF v - 64 * ε ≤ p' gM := hfloorRows.2.2.2
        _ = m v := hpriceM v gM hgM
    have hqFloor : rF v / 2 - 56 * ε ≤ q v := by
      calc
        rF v / 2 - 56 * ε ≤ p' gL := hfloorRows.2.2.1
        _ = q v := hpriceL v gL hgL
    have hPfloorRaw := s.upperBuyerFin_highPrice_ge_twiceFloor_sub_scaleError
      G hG v e ε (rF v) (rU v) (m v) P
      he1 hε haccuracy x p' hHZ'
      (hpriceF v) (hpriceU v) (hpriceM v) hpriceH hmFloor
    have hτ0 : (0 : ℝ) ≤ (s.referenceTolerance : ℝ) := by
      exact_mod_cast (s.floor_referenceTolerance_window).1
    have hk0 : (0 : ℝ) ≤ (s.k : ℝ) := by
      exact_mod_cast Nat.zero_le s.k
    have hPfloor : 2 * rF v -
        ((s.referenceTolerance : ℝ) +
          677 * (s.k : ℝ) * ε) ≤ P := by
      nlinarith [hPfloorRaw, mul_nonneg hk0 hε0, hτ0]
    obtain ⟨βF, μF, βU, μU, hdualF, hβF,
      hdualU, hβU, hμU⟩ :=
      s.exists_claimThree_commonDemandDuals
        G hG v ε (rF v) (rU v) hε0 hεhi
        x p' hHZ' (hpriceF v) (hpriceU v)
    have hpositiveRaw := s.upperBuyer_highTargetExpenditure_ge_half_of_HZ
      G hG v ε P (3 / (16 * (s.k : ℝ))) q
      hε0 hPmin rfl (by linarith : (s.k : ℝ) * ε ≤ 1 / 2000)
      x p' hHZ' hpriceH (fun u _ => hpriceL u)
      (fun u _ => (hqWindow u).2)
      (fun u _ => (hqWindow u).1)
    rw [s.highTargetUpperPayersFin_eq_upperBuyerSetFin G v]
      at hpositiveRaw
    have hiU : (s.buyerSetFin G (s.upperBuyerSet G v)).Nonempty := by
      apply Finset.card_pos.mp
      rw [s.buyerSetFin_card G, s.upperBuyerSet_card G v]
      have ho : 1 ≤ (G.outNeighbors v).card := (hG.2.2 v).1
      have hko : s.k ≤ s.k * (G.outNeighbors v).card := by
        simpa using Nat.mul_le_mul_left s.k ho
      have hsmall : 65 ≤ s.k := (by decide : 65 ≤ 28032).trans s.k_lower
      have hmany := hsmall.trans hko
      have hmul := Nat.mul_le_mul_left 4 hmany
      change 0 < 4 * s.k * (G.outNeighbors v).card - 256
      rw [Nat.mul_assoc]
      omega
    obtain ⟨iU, hiU⟩ := hiU
    have hmain := s.claimTwo_absolutePriceComparisons_of_marketWindows
      G hG v iU gL gM gR hiU hgL hgM hgR
      e ε P (m v) (q v) (rF v) βU μU βF μF
      he7 hε0 haccuracy hPmin hPmax
      hPwindow.1 hPwindow.2 hPfloor hfloorRows.2.1
      hmFloor hqFloor (hqWindow v).2 (hqWindow v).1
      hμU hβU hβF x p' hHZ'
      hpriceH (hpriceM v) (hpriceL v) (hpriceF v)
      hdualU hdualF hpositiveRaw
    dsimp only at hmain
    rw [show P = s.highGroupMinimumPrice G hG p v from
      (s.highGroupMinimumPrice_equalized_idempotent G hG p v)] at hmain
    exact hmain
  constructor
  · intro v
    exact (hcomparisons v).2
  · intro v
    exact (hcomparisons v).1

/-- Claim 3's normalized market solution with the sharp Claim 2 inputs
constructed by the source's own Claim 1/2 market argument. -/
theorem thresholdSolution_of_restrictedHZ_sourceAccuracy
    (hG : G.IsAdmissible) (hr : 1000 ≤ s.r)
    (e ε : ℝ) (he : e ≤ 1 / 1000000000000)
    (hε : 0 < ε)
    (haccuracy : ε ≤ e / (12 * (s.k : ℝ)) ^ 2)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p) :
    G.IsThresholdSolution ((1 : ℝ) / 200)
      (s.decodeThreshold G hG
        (hzGroupMinimumPrice (s.marketGoodGroupTag G hG) p)) := by
  have hscaled := s.scale_mul_error_le_oneMillion_of_source_accuracy
    e ε (by linarith : e ≤ 1) (le_of_lt hε) haccuracy
  have hk : (1 : ℝ) ≤ (s.k : ℝ) := by
    exact_mod_cast (show 1 ≤ s.k from
      (by decide : 1 ≤ 28032).trans s.k_lower)
  have hεhi : ε ≤ 1 / 100 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (le_of_lt hε), hscaled]
  obtain ⟨hqm, hmP⟩ :=
    s.claimTwo_canonicalComparisons_of_restrictedHZ
      G hG e ε he hε haccuracy x p hHZ
  exact s.thresholdSolution_of_normalizedMarketClaimTwo
    G hG hr e ε he hε hεhi haccuracy x p hHZ hqm hmP

end ThresholdMarketScale

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- The Section 4 mathematical hardness direction for the explicit
three-value HZ market at the selected source accuracy. -/
theorem pureCircuit_solution_of_restrictedHZ_sourceAccuracy
    (s : ThresholdMarketScale)
    (hC : C.WellFormed)
    (hG : (thresholdGraphOfPureCircuit C).IsAdmissible)
    (hr : 1000 ≤ s.r)
    (e ε : ℝ) (he : e ≤ 1 / 1000000000000)
    (hε : 0 < ε)
    (haccuracy : ε ≤ e / (12 * (s.k : ℝ)) ^ 2)
    (x : Fin (s.marketSize (thresholdGraphOfPureCircuit C)) →
      Fin (s.marketSize (thresholdGraphOfPureCircuit C)) → ℝ)
    (p : Fin (s.marketSize (thresholdGraphOfPureCircuit C)) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε
      (s.marketValueFin (thresholdGraphOfPureCircuit C) hG) x p) :
    C.IsSolution (fun v =>
      thresholdDecode ((1 : ℝ) / 200)
        ((s.decodeThreshold (thresholdGraphOfPureCircuit C) hG
          (hzGroupMinimumPrice
            (s.marketGoodGroupTag (thresholdGraphOfPureCircuit C) hG) p))
          (thresholdGadgetVertexEquiv n gates (thresholdOriginal v)))) := by
  have hthreshold := s.thresholdSolution_of_restrictedHZ_sourceAccuracy
    (thresholdGraphOfPureCircuit C) hG hr e ε he hε
    haccuracy x p hHZ
  exact thresholdGraphSolution_pureCircuit C ((1 : ℝ) / 200)
    (s.decodeThreshold (thresholdGraphOfPureCircuit C) hG
      (hzGroupMinimumPrice
        (s.marketGoodGroupTag (thresholdGraphOfPureCircuit C) hG) p))
    hC (by norm_num) hthreshold

end FairDivision.FE.Hardness
