import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimThree.HardnessThresholdClaimThreeChosenAccuracy
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimOne.HardnessThresholdClaimOneTwoGroupFields
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdFloorReferencePrice
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Accounts.HardnessThresholdGroupPriceIdempotence
import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitMarketBridge

/-!
# Normalized-price Claim 3 decoder and circuit answer bridge

The grouped minimum of a restricted-HZ answer is still a restricted-HZ
answer.  The five named good-role prices are then selected from their
nonempty role groups.  This module eliminates all group-price-uniformity
premises from the final Claim 3 statement and carries the result back to
the source Pure-Circuit instance.  Its two sharp Claim 2 comparisons
remain explicit until the Claim 1/2 market window chain is closed.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The low price in the group-minimum market, selected from the named
nonempty low-good group. -/
noncomputable def claimThreeLowPrice
    (hG : G.IsAdmissible)
    (p : Fin (s.marketSize G) → ℝ) (v : Fin n) : ℝ :=
  Classical.choose (s.lowGroup_minPrice_uniform G hG v p)

/-- The middle price in the group-minimum market. -/
noncomputable def claimThreeMiddlePrice
    (hG : G.IsAdmissible)
    (p : Fin (s.marketSize G) → ℝ) (v : Fin n) : ℝ :=
  Classical.choose (s.middleGroup_minPrice_uniform G hG v p)

/-- The all-vertex Claim 3 decoder on the actual reported market.  The
two comparison hypotheses refer to the canonical prices selected above,
so uniformity is proved here and is not a market assumption. -/
theorem thresholdSolution_of_normalizedMarketClaimTwo
    (hG : G.IsAdmissible) (hr : 1000 ≤ s.r)
    (e ε : ℝ) (he : e ≤ 1 / 1000000000000)
    (hε : 0 < ε) (hεhi : ε ≤ 1 / 100)
    (haccuracy : ε ≤ e / (12 * (s.k : ℝ)) ^ 2)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hqm : ∀ v : Fin n,
      |s.claimThreeLowPrice G hG p v -
        s.claimThreeMiddlePrice G hG p v / 2| ≤
        s.claimThreeComparisonTolerance ε)
    (hmP : ∀ v : Fin n,
      |s.claimThreeMiddlePrice G hG p v -
        s.highGroupMinimumPrice G hG p v / 2| ≤
        s.claimThreeComparisonTolerance ε) :
    G.IsThresholdSolution ((1 : ℝ) / 200)
      (s.decodeThreshold G hG
        (hzGroupMinimumPrice (s.marketGoodGroupTag G hG) p)) := by
  classical
  let p' := hzGroupMinimumPrice (s.marketGoodGroupTag G hG) p
  let q : Fin n → ℝ := s.claimThreeLowPrice G hG p
  let m : Fin n → ℝ := s.claimThreeMiddlePrice G hG p
  let rF : Fin n → ℝ := fun v =>
    Classical.choose (s.floorReferenceGroup_minPrice_uniform G hG v p)
  let rU : Fin n → ℝ := fun v =>
    Classical.choose (s.upperReferenceGroup_minPrice_uniform G hG v p)
  have hHZ' : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p' :=
    s.restrictedHZ_of_marketGroupMinimumPrice G hG ε x p hHZ
  have hpriceF : ∀ v : Fin n, ∀ g ∈
      s.goodSetFin G hG (s.floorReferenceGoodSet G v),
        p' g = rF v := by
    intro v g hg
    exact Classical.choose_spec
      (s.floorReferenceGroup_minPrice_uniform G hG v p) g hg
  have hpriceL : ∀ v : Fin n, ∀ g ∈
      s.goodSetFin G hG (s.lowGoodSet G v), p' g = q v := by
    intro v g hg
    exact Classical.choose_spec
      (s.lowGroup_minPrice_uniform G hG v p) g hg
  have hpriceM : ∀ v : Fin n, ∀ g ∈
      s.goodSetFin G hG (s.middleGoodSet G v), p' g = m v := by
    intro v g hg
    exact Classical.choose_spec
      (s.middleGroup_minPrice_uniform G hG v p) g hg
  have hpriceU : ∀ v : Fin n, ∀ g ∈
      s.goodSetFin G hG (s.upperReferenceGoodSet G v),
        p' g = rU v := by
    intro v g hg
    exact Classical.choose_spec
      (s.upperReferenceGroup_minPrice_uniform G hG v p) g hg
  have hpriceH : ∀ v : Fin n, ∀ g ∈
      s.goodSetFin G hG (s.highGoodSet G v),
        p' g = s.highGroupMinimumPrice G hG p' v := by
    intro v g hg
    obtain ⟨P, hPall⟩ := s.highGroup_minPrice_uniform G hG v p
    have hrepTyped :
        s.highGoodRepresentative G v ∈ s.highGoodSet G v := by
      apply (s.mem_highGoodSet_iff_goodRole G v _).2
      rfl
    have hrepFin :
        (s.goodEquivFin G hG) (s.highGoodRepresentative G v) ∈
          s.goodSetFin G hG (s.highGoodSet G v) := by
      apply (s.mem_goodSetFin_iff G hG (s.highGoodSet G v) _).2
      simpa using hrepTyped
    have hP : s.highGroupMinimumPrice G hG p v = P := by
      simpa [highGroupMinimumPrice, p'] using
        hPall ((s.goodEquivFin G hG)
          (s.highGoodRepresentative G v)) hrepFin
    have hP' : s.highGroupMinimumPrice G hG p' v = P := by
      rw [s.highGroupMinimumPrice_equalized_idempotent G hG p v]
      exact hP
    exact (hPall g hg).trans hP'.symm
  have hmP' : ∀ v : Fin n,
      |m v - s.highGroupMinimumPrice G hG p' v / 2| ≤
        s.claimThreeComparisonTolerance ε := by
    intro v
    rw [s.highGroupMinimumPrice_equalized_idempotent G hG p v]
    exact hmP v
  have hqm' : ∀ v : Fin n,
      |q v - m v / 2| ≤ s.claimThreeComparisonTolerance ε := hqm
  exact s.thresholdSolution_of_marketClaimTwo_sourceAccuracy
    G hG hr e ε he hε hεhi haccuracy
    x p' hHZ' q m rF rU
    hpriceF hpriceL hpriceM hpriceH hpriceU hqm' hmP'

end ThresholdMarketScale

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- Section 4's graph-to-circuit answer theorem, with the single
remaining sharp Claim 2 market input displayed explicitly.  The actual
restricted-HZ answer is normalized and decoded inside this proof. -/
theorem pureCircuit_solution_of_restrictedHZ_claimTwoPrices
    (s : ThresholdMarketScale)
    (hC : C.WellFormed)
    (hG : (thresholdGraphOfPureCircuit C).IsAdmissible)
    (hr : 1000 ≤ s.r)
    (e ε : ℝ) (he : e ≤ 1 / 1000000000000)
    (hε : 0 < ε) (hεhi : ε ≤ 1 / 100)
    (haccuracy : ε ≤ e / (12 * (s.k : ℝ)) ^ 2)
    (x : Fin (s.marketSize (thresholdGraphOfPureCircuit C)) →
      Fin (s.marketSize (thresholdGraphOfPureCircuit C)) → ℝ)
    (p : Fin (s.marketSize (thresholdGraphOfPureCircuit C)) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε
      (s.marketValueFin (thresholdGraphOfPureCircuit C) hG) x p)
    (hqm : ∀ v : Fin (n + gates * 4),
      |s.claimThreeLowPrice (thresholdGraphOfPureCircuit C) hG p v -
        s.claimThreeMiddlePrice (thresholdGraphOfPureCircuit C)
          hG p v / 2| ≤
        s.claimThreeComparisonTolerance ε)
    (hmP : ∀ v : Fin (n + gates * 4),
      |s.claimThreeMiddlePrice (thresholdGraphOfPureCircuit C)
          hG p v -
        s.highGroupMinimumPrice (thresholdGraphOfPureCircuit C)
          hG p v / 2| ≤
        s.claimThreeComparisonTolerance ε) :
    C.IsSolution (fun v =>
      thresholdDecode ((1 : ℝ) / 200)
        ((s.decodeThreshold (thresholdGraphOfPureCircuit C) hG
          (hzGroupMinimumPrice
            (s.marketGoodGroupTag (thresholdGraphOfPureCircuit C) hG) p))
          (thresholdGadgetVertexEquiv n gates (thresholdOriginal v)))) := by
  have hthreshold :=
    s.thresholdSolution_of_normalizedMarketClaimTwo
      (thresholdGraphOfPureCircuit C) hG hr e ε he hε hεhi
      haccuracy x p hHZ hqm hmP
  exact thresholdGraphSolution_pureCircuit C ((1 : ℝ) / 200)
    (s.decodeThreshold (thresholdGraphOfPureCircuit C) hG
      (hzGroupMinimumPrice
        (s.marketGoodGroupTag (thresholdGraphOfPureCircuit C) hG) p))
    hC (by norm_num) hthreshold

end FairDivision.FE.Hardness
