import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZWireBestResponseBound
import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdIncomingWireReferenceBounds

/-!
# Actual wire buyer's high expenditure from approximate HZ demand

This specializes the two-group HZ row algebra and both explicit benchmark
bundles to one named wire buyer. The low and high group prices and their
Claim 1 window remain visible hypotheses. No dual-multiplier premise is
introduced.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Source low and head high goods are disjoint in the square market. -/
theorem wireLowHigh_disjoint (hG : G.IsAdmissible)
    (u : Fin n) (v : G.outNeighbors u) :
    Disjoint
      (s.goodSetFin G hG (s.lowGoodSet G u))
      (s.goodSetFin G hG (s.highGoodSet G v.1)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro g hgL hgH
  let typedGood := (s.goodEquivFin G hG).symm g
  have hLrole : s.goodRole G typedGood = .low u :=
    (s.mem_lowGoodSet_iff_goodRole G u typedGood).mp
      ((s.mem_goodSetFin_iff G hG (s.lowGoodSet G u) g).mp hgL)
  have hHrole : s.goodRole G typedGood = .high v.1 :=
    (s.mem_highGoodSet_iff_goodRole G v.1 typedGood).mp
      ((s.mem_goodSetFin_iff G hG (s.highGoodSet G v.1) g).mp hgH)
  rw [hLrole] at hHrole
  cases hHrole

/-- The actual restricted-HZ answer spends at most the two-benchmark
numerical bound on the wire's head high-good group. -/
theorem wireBuyer_highExpenditure_le_of_HZ
    (hG : G.IsAdmissible)
    (u : Fin n) (v : G.outNeighbors u) (a : Fin s.wireMultiplicity)
    (ε P q δ : ℝ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hP : 7 / 2 ≤ P)
    (hq0 : 0 ≤ q) (hqhi : q ≤ 11 / 10)
    (hqlower : 1 - δ - 59 * ε ≤ q)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceL : ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G u),
      p g = q)
    (hpriceH : ∀ g ∈ s.goodSetFin G hG (s.highGoodSet G v.1),
      p g = P)
    (gL gH : Fin (s.marketSize G))
    (hgL : gL ∈ s.goodSetFin G hG (s.lowGoodSet G u))
    (hgH : gH ∈ s.goodSetFin G hG (s.highGoodSet G v.1)) :
    (∑ g ∈ s.goodSetFin G hG (s.highGoodSet G v.1),
      p g * x
        ((s.buyerEquivFin G)
          (⟨u, .inr (.inr (.inr (.inl (a, v))))⟩ : s.ListedBuyer G)) g) ≤
      (3 / 2) * δ + 99 * ε := by
  classical
  let i : Fin (s.marketSize G) := (s.buyerEquivFin G)
    (⟨u, .inr (.inr (.inr (.inl (a, v))))⟩ : s.ListedBuyer G)
  let Low := s.goodSetFin G hG (s.lowGoodSet G u)
  let High := s.goodSetFin G hG (s.highGoodSet G v.1)
  let Lmass : ℝ := ∑ g ∈ Low, x i g
  let Hmass : ℝ := ∑ g ∈ High, x i g
  have hdisj : Disjoint Low High := s.wireLowHigh_disjoint G hG u v
  have hu (g : Fin (s.marketSize G)) :
      s.marketValueFin G hG i g =
        if g ∈ Low then 1 / 2 else if g ∈ High then 1 else 0 := by
    exact s.wireBuyer_marketValueFin_eq G hG u v a g
  have hHmass : 0 ≤ Hmass := by
    dsimp [Hmass]
    apply Finset.sum_nonneg
    intro g _
    exact hHZ.1.1 i g
  have hvalue : crossValue (s.marketValueFin G hG) x i i =
      Hmass + Lmass / 2 := by
    have hsum := hzWireValue_eq_twoGroupMasses
      (x i) (s.marketValueFin G hG i) Low High hdisj hu
    change (∑ g : Fin (s.marketSize G),
      x i g * s.marketValueFin G hG i g) = _
    rw [hsum]
    dsimp [Hmass, Lmass]
    ring
  have hpoint :=
    (noZeroValueExpenditure_iff_pointwise
      (s.marketValueFin G hG) x p hHZ.1.1 hHZ.2.1).mp
      hHZ.2.2.2.2.2
  have houtside (g : Fin (s.marketSize G))
      (hgL : g ∉ Low) (hgH : g ∉ High) : x i g * p g = 0 := by
    calc
      x i g * p g = p g * x i g := mul_comm _ _
      _ = 0 := hpoint i g (by rw [hu g]; simp [hgL, hgH])
  have hspending : matchingSpending p x i =
      P * Hmass + q * Lmass := by
    have hsum := hzWireSpending_eq_twoGroupMasses
      (x i) p Low High hdisj q P
      (by simpa only [Low] using hpriceL)
      (by simpa only [High] using hpriceH)
      houtside
    simpa only [matchingSpending, Hmass, Lmass] using hsum
  have hdear : 1 ≤ q → ∃ y : Fin (s.marketSize G) → ℝ,
      IsHZBudgetBundle p y ∧
      (∑ g : Fin (s.marketSize G),
        y g * s.marketValueFin G hG i g) = 1 / (2 * q) := by
    intro hq
    exact s.wireBuyer_lowDear_budgetBenchmark G hG u v a
      ε q hq x p hHZ gL hgL (hpriceL gL hgL)
  have hcheap : q < 1 → ∃ t : ℝ,
      0 ≤ t ∧ (P - q) * t = 1 - q ∧
      ∃ y : Fin (s.marketSize G) → ℝ,
        IsHZBudgetBundle p y ∧
        (∑ g : Fin (s.marketSize G),
          y g * s.marketValueFin G hG i g) = (1 + t) / 2 := by
    intro hq
    exact s.wireBuyer_lowCheap_budgetBenchmark G hG u v a
      q P hq0 hq hP p gL gH hgL hgH
      (hpriceL gL hgL) (hpriceH gH hgH)
  have hbound := hzWireHighSpend_le_of_HZBenchmarks
    ε P q δ Hmass Lmass (s.marketValueFin G hG) x p i hHZ
    hε hδ hP hq0 hqhi hqlower hHmass hvalue hspending
    hdear hcheap
  calc
    (∑ g ∈ s.goodSetFin G hG (s.highGoodSet G v.1), p g * x i g) =
        P * Hmass := by
      dsimp [Hmass, High]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g hg
      rw [hpriceH g hg]
    _ ≤ (3 / 2) * δ + 99 * ε := hbound

end ThresholdMarketScale
end FairDivision.FE.Hardness
