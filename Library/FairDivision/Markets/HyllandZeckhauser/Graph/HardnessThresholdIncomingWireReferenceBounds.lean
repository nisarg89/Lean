import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdIncomingWireRows
import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZWireReferenceBounds
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketZeroGood
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessRestrictedHZZeroGood

/-!
# Two feasible benchmark bundles for each actual wire buyer

For a named source-to-target wire, the source low-good price is `q` and
head high-good price is `P`. The explicit three-valued market row and the
free balancing column specialize the two generic HZ wire benchmarks.
Both conclusions concern actual square-market buyers and goods.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Every wire buyer values a source low good at one half. -/
theorem wireBuyer_value_low (hG : G.IsAdmissible)
    (u : Fin n) (v : G.outNeighbors u) (a : Fin s.wireMultiplicity)
    (gL : Fin (s.marketSize G))
    (hgL : gL ∈ s.goodSetFin G hG (s.lowGoodSet G u)) :
    s.marketValueFin G hG
      ((s.buyerEquivFin G)
        (⟨u, .inr (.inr (.inr (.inl (a, v))))⟩ : s.ListedBuyer G)) gL =
      1 / 2 := by
  rw [s.wireBuyer_marketValueFin_eq G hG u v a gL]
  simp [hgL]

/-- Every wire buyer values a head high good at one. -/
theorem wireBuyer_value_high (hG : G.IsAdmissible)
    (u : Fin n) (v : G.outNeighbors u) (a : Fin s.wireMultiplicity)
    (gH : Fin (s.marketSize G))
    (hgH : gH ∈ s.goodSetFin G hG (s.highGoodSet G v.1)) :
    s.marketValueFin G hG
      ((s.buyerEquivFin G)
        (⟨u, .inr (.inr (.inr (.inl (a, v))))⟩ : s.ListedBuyer G)) gH =
      1 := by
  have hHrole :=
    (s.mem_highGoodSet_iff_goodRole G v.1
      ((s.goodEquivFin G hG).symm gH)).mp
      ((s.mem_goodSetFin_iff G hG (s.highGoodSet G v.1) gH).mp hgH)
  have hnL : gH ∉ s.goodSetFin G hG (s.lowGoodSet G u) := by
    intro hgL
    have hLrole :=
      (s.mem_lowGoodSet_iff_goodRole G u
        ((s.goodEquivFin G hG).symm gH)).mp
        ((s.mem_goodSetFin_iff G hG (s.lowGoodSet G u) gH).mp hgL)
    rw [hLrole] at hHrole
    cases hHrole
  rw [s.wireBuyer_marketValueFin_eq G hG u v a gH]
  simp [hnL, hgH]

/-- At low price at least one, an actual wire buyer has a feasible
fractional low-good bundle. The filler is an existing zero-valued,
zero-priced balancing good, obtained from restricted HZ clearing. -/
theorem wireBuyer_lowDear_budgetBenchmark (hG : G.IsAdmissible)
    (u : Fin n) (v : G.outNeighbors u) (a : Fin s.wireMultiplicity)
    (ε q : ℝ) (hq : 1 ≤ q)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (gL : Fin (s.marketSize G))
    (hgL : gL ∈ s.goodSetFin G hG (s.lowGoodSet G u))
    (hpL : p gL = q) :
    ∃ y : Fin (s.marketSize G) → ℝ,
      IsHZBudgetBundle p y ∧
      (∑ g : Fin (s.marketSize G), y g *
        s.marketValueFin G hG
          ((s.buyerEquivFin G)
            (⟨u, .inr (.inr (.inr (.inl (a, v))))⟩ : s.ListedBuyer G)) g) =
        1 / (2 * q) := by
  let i := (s.buyerEquivFin G)
    (⟨u, .inr (.inr (.inr (.inl (a, v))))⟩ : s.ListedBuyer G)
  obtain ⟨g₀, hzero⟩ := s.exists_marketValueFin_zero_good G hG
  have huL : s.marketValueFin G hG i gL = 1 / 2 :=
    s.wireBuyer_value_low G hG u v a gL hgL
  have hu₀ : s.marketValueFin G hG i g₀ = 0 := hzero i
  have hneq : gL ≠ g₀ := by
    intro heq
    have h := huL
    rw [heq, hu₀] at h
    norm_num at h
  have hp₀ : p g₀ = 0 :=
    restrictedHZ_zeroColumn_price_zero ε
      (s.marketValueFin G hG) x p hHZ g₀ hzero
  exact hzWireLowDear_budgetBenchmark
    (s.marketValueFin G hG i) p gL g₀ hneq q hq hpL hp₀ huL hu₀

/-- Below unit low price, an actual wire buyer has a feasible mixed
source-low/head-high bundle with its exact benchmark utility. -/
theorem wireBuyer_lowCheap_budgetBenchmark (hG : G.IsAdmissible)
    (u : Fin n) (v : G.outNeighbors u) (a : Fin s.wireMultiplicity)
    (q P : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hP : 7 / 2 ≤ P)
    (p : Fin (s.marketSize G) → ℝ)
    (gL gH : Fin (s.marketSize G))
    (hgL : gL ∈ s.goodSetFin G hG (s.lowGoodSet G u))
    (hgH : gH ∈ s.goodSetFin G hG (s.highGoodSet G v.1))
    (hpL : p gL = q) (hpH : p gH = P) :
    ∃ t : ℝ, 0 ≤ t ∧ (P - q) * t = 1 - q ∧
      ∃ y : Fin (s.marketSize G) → ℝ,
        IsHZBudgetBundle p y ∧
        (∑ g : Fin (s.marketSize G), y g *
          s.marketValueFin G hG
            ((s.buyerEquivFin G)
              (⟨u, .inr (.inr (.inr (.inl (a, v))))⟩ : s.ListedBuyer G)) g) =
          (1 + t) / 2 := by
  let i := (s.buyerEquivFin G)
    (⟨u, .inr (.inr (.inr (.inl (a, v))))⟩ : s.ListedBuyer G)
  have huL : s.marketValueFin G hG i gL = 1 / 2 :=
    s.wireBuyer_value_low G hG u v a gL hgL
  have huH : s.marketValueFin G hG i gH = 1 :=
    s.wireBuyer_value_high G hG u v a gH hgH
  have hneq : gL ≠ gH := by
    intro heq
    have h := huL
    rw [heq, huH] at h
    norm_num at h
  exact hzWireLowCheap_budgetBenchmark
    (s.marketValueFin G hG i) p gL gH hneq q P hq0 hq1 hP
    hpL hpH huL huH

end ThresholdMarketScale
end FairDivision.FE.Hardness
