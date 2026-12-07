import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdFloorAverageRows
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketZeroGood
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessRestrictedHZZeroGood
import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZDemandAttainment

/-!
# Named floor-population average and explicit dual errors

This source-staged Claim 1 bridge combines the actual threshold-market floor
rows with the finite averaging core. The two displayed margin hypotheses are
the precise small-error/reference-interval inequalities that must be proved
from the manuscript's parameter choice. They are not hidden inside an
`O_a` term. A common attained floor-demand dual is kept explicit until the
identical-row KKT transport is connected.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The actual floor rows are identical, so one attained individual
demand dual serves the entire named floor population. Restricted HZ makes
a globally worthless balancing good a zero-price free filler, allowing
use of the compiled finite demand-duality theorem. -/
theorem exists_floorBuyerFin_commonDemandDual
    (hG : G.IsAdmissible) (v : Fin n)
    (ε : ℝ)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p) :
    ∃ β μ : ℝ,
      ∀ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
        IsHZDemandDualOptimal (s.marketValueFin G hG i) p β μ := by
  classical
  let I := s.buyerSetFin G (s.floorBuyerSet G v)
  obtain ⟨i₀, hi₀⟩ := s.floorBuyerFin_population_nonempty G hG v
  obtain ⟨g₀, hzero⟩ := s.exists_marketValueFin_zero_good G hG
  have hp₀ : p g₀ = 0 :=
    restrictedHZ_zeroColumn_price_zero ε
      (s.marketValueFin G hG) x p hHZ g₀ hzero
  obtain ⟨β, μ, hdual₀⟩ := exists_hzDemandDual
    (s.marketValueFin G hG i₀) p g₀
    (fun g => (s.marketValueFin_unit_interval G hG i₀ g).2)
    hp₀ (hzero i₀)
  refine ⟨β, μ, ?_⟩
  intro i hi
  have hiRole : s.buyerRole G ((s.buyerEquivFin G).symm i) = .floor v :=
    (s.mem_floorBuyerSet_iff_buyerRole G v
      ((s.buyerEquivFin G).symm i)).mp
      ((s.mem_buyerSetFin_iff G (s.floorBuyerSet G v) i).mp hi)
  have hi₀Role : s.buyerRole G ((s.buyerEquivFin G).symm i₀) = .floor v :=
    (s.mem_floorBuyerSet_iff_buyerRole G v
      ((s.buyerEquivFin G).symm i₀)).mp
      ((s.mem_buyerSetFin_iff G (s.floorBuyerSet G v) i₀).mp hi₀)
  have hrows : s.marketValueFin G hG i =
      s.marketValueFin G hG i₀ := by
    funext g
    have h := s.marketUtility_eq_of_buyerRole_eq G
      ((s.buyerEquivFin G).symm i)
      ((s.buyerEquivFin G).symm i₀)
      ((s.goodEquivFin G hG).symm g)
      (hiRole.trans hi₀Role.symm)
    exact congrArg (fun q : ℚ => (q : ℝ)) h
  rw [hrows]
  exact hdual₀

/-- At the actual floor population, the manuscript's positive reference
and zero-good average quantities imply `μ ≤ 12ε` and reference reduced
slack at most `16ε`. The margin assumptions are division-free forms of
`1/r_F - ε - θ ≥ 1/8` and
`1 - θ - (1+ε)/r_F ≥ 1/6`, with `θ=1/4`. -/
theorem floorBuyerFin_averageDualErrors
    (hG : G.IsAdmissible) (v : Fin n)
    (ε r : ℝ) (hε : 0 ≤ ε) (hr : 1 < r)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hprice : ∀ g ∈ s.goodSetFin G hG
      (s.floorReferenceGoodSet G v), p g = r)
    (β μ : ℝ)
    (hdual : ∀ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p β μ)
    (hreferenceMargin : r * ((1 / 8 : ℝ) + ε + 1 / 4) ≤ 1)
    (hzeroMargin : r * ((1 / 6 : ℝ) + 1 / 4) + 1 + ε ≤ r) :
    (1 / 8 : ℝ) *
        ((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ) ≤
      ∑ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
        bundleMass x
          (s.goodSetFin G hG (s.floorReferenceGoodSet G v)) i ∧
    (1 / 6 : ℝ) *
        ((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ) ≤
      ∑ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
        bundleMass x
          (Finset.univ \ (
            s.goodSetFin G hG (s.floorReferenceGoodSet G v) ∪
            s.goodSetFin G hG (s.lowMiddleGoodSet G v))) i ∧
    μ ≤ 12 * ε ∧ β * r + μ - 1 ≤ 16 * ε := by
  classical
  let I := s.buyerSetFin G (s.floorBuyerSet G v)
  let R := s.goodSetFin G hG (s.floorReferenceGoodSet G v)
  let T := s.goodSetFin G hG (s.lowMiddleGoodSet G v)
  let Z : Finset (Fin (s.marketSize G)) := Finset.univ \ (R ∪ T)
  have hI : I.Nonempty := s.floorBuyerFin_population_nonempty G hG v
  have hR : R.Nonempty := s.floorBuyerFin_reference_nonempty G hG v
  have hsupply : (T.card : ℝ) ≤ (I.card : ℝ) * (1 / 4 : ℝ) := by
    simpa only [I, T, div_eq_mul_inv, one_mul] using
      (s.floorBuyerFin_targetSupply_quarter G hG v)
  have hvalue : ∀ i ∈ I, ∀ g : Fin (s.marketSize G),
      s.marketValueFin G hG i g ≤
        (if g ∈ R then (1 : ℝ) else 0) +
          (if g ∈ T then (1 : ℝ) else 0) := by
    intro i hi g
    exact s.floorBuyerFin_value_le_reference_targetIndicators
      G hG v i hi g
  have hreference : ∀ i ∈ I, ∀ g ∈ R,
      s.marketValueFin G hG i g = 1 := by
    intro i hi g hg
    exact s.floorBuyerFin_referenceValue G hG v i g hi hg
  have hzero : ∀ i ∈ I, ∀ g ∈ Z,
      s.marketValueFin G hG i g = 0 := by
    intro i hi g hg
    have hgNot : g ∉ R ∪ T := (Finset.mem_sdiff.mp hg).2
    have hgR : g ∉ R := by
      intro h
      exact hgNot (Finset.mem_union.mpr (Or.inl h))
    have hgT : g ∉ T := by
      intro h
      exact hgNot (Finset.mem_union.mpr (Or.inr h))
    exact s.floorBuyerFin_zero_outsideReferenceTargets
      G hG v i g hi hgR hgT
  have hnonneg : ∀ i ∈ I, ∀ g : Fin (s.marketSize G),
      0 ≤ s.marketValueFin G hG i g := by
    intro i _ g
    rcases s.marketValueFin_threeValues G hG i g with h | h | h <;>
      rw [h] <;> norm_num
  have hbenchmark := hzUnitReference_budgetBenchmark_lower r hr
    (s.marketValueFin G hG) p I R hR hprice hHZ.2.2.1
    hreference hnonneg
  have hRmass := hzFloorAverage_referenceMass_lower
    ε r (1 / 4) (1 / 8) (by linarith : 0 < r)
    (s.marketValueFin G hG) x p hHZ I R T hI hvalue hbenchmark
    hsupply hreferenceMargin
  have hcover : ∀ i ∈ I,
      1 ≤ bundleMass x Z i + bundleMass x T i + bundleMass x R i := by
    intro i _
    exact hzComplementMass_cover x hHZ.1 R T i
  have hZmass := hzFloorAverage_zeroMass_lower
    ε r (1 / 4) (1 / 6) (by linarith : 0 < r)
    (s.marketValueFin G hG) x p hHZ I R T Z hprice hcover
    hsupply hzeroMargin
  have herrors := hzFloorAverage_dualError_explicit
    ε r hε (s.marketValueFin G hG) x p hHZ I R Z
    hI hR hprice hreference hzero β μ hdual hRmass hZmass
  exact ⟨hRmass, hZmass, herrors.1, herrors.2⟩

end ThresholdMarketScale
end FairDivision.FE.Hardness
