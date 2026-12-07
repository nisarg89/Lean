import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Accounts.HardnessThresholdConcreteTargetAccount
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Accounts.HardnessThresholdTargetCountIdentity

/-!
# Actual target revenue versus its ideal high-price slope

Claim 3's ideal residual uses low price `P/4` and middle price `P/2`.
The actual target prices differ by the Claim 2 comparison errors.  This
finite-supply calculation carries those errors without replacing actual
revenue by an equality.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

theorem targetRevenue_priceError
    (L M H q m P E₁ E₂ : ℝ)
    (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hE₁ : |q - P / 4| ≤ E₁)
    (hE₂ : |m - P / 2| ≤ E₂) :
    |(L * q + M * m + H * P) -
      (L / 4 + M / 2 + H) * P| ≤ L * E₁ + M * E₂ := by
  have hsplit : (L * q + M * m + H * P) -
      (L / 4 + M / 2 + H) * P =
      L * (q - P / 4) + M * (m - P / 2) := by ring
  rw [hsplit]
  calc
    |L * (q - P / 4) + M * (m - P / 2)| ≤
        |L * (q - P / 4)| + |M * (m - P / 2)| := abs_add_le _ _
    _ = L * |q - P / 4| + M * |m - P / 2| := by
      simp [abs_mul, abs_of_nonneg hL, abs_of_nonneg hM]
    _ ≤ L * E₁ + M * E₂ :=
      add_le_add
        (mul_le_mul_of_nonneg_left hE₁ hL)
        (mul_le_mul_of_nonneg_left hE₂ hM)

namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The actual named target-good revenue differs from the manuscript's
ideal slope `4k·outdegree·P` by the low/middle supply-weighted price
comparison errors. -/
theorem targetRevenueFin_idealSlope_error
    (hG : G.IsAdmissible) (v : Fin n)
    (q m P E₁ E₂ : ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hpriceL : ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G v), p g = q)
    (hpriceM : ∀ g ∈ s.goodSetFin G hG (s.middleGoodSet G v), p g = m)
    (hpriceH : ∀ g ∈ s.goodSetFin G hG (s.highGoodSet G v), p g = P)
    (hE₁ : |q - P / 4| ≤ E₁)
    (hE₂ : |m - P / 2| ≤ E₂) :
    |s.targetRevenueFin G hG v p -
      (4 * (s.k : ℝ) * ((G.outNeighbors v).card : ℝ)) * P| ≤
      (s.lowGoods (G.outNeighbors v).card : ℝ) * E₁ +
      (s.middleGoods (G.outNeighbors v).card : ℝ) * E₂ := by
  let o := (G.outNeighbors v).card
  have ho : 1 ≤ o := (hG.2.2 v).1
  have hLcard :
      (s.goodSetFin G hG (s.lowGoodSet G v)).card = s.lowGoods o := by
    rw [s.goodSetFin_card G hG, s.lowGoodSet_card G v]
  have hMcard :
      (s.goodSetFin G hG (s.middleGoodSet G v)).card = s.middleGoods o := by
    rw [s.goodSetFin_card G hG, s.middleGoodSet_card G v]
  have hHcard :
      (s.goodSetFin G hG (s.highGoodSet G v)).card = s.highGoods := by
    rw [s.goodSetFin_card G hG, s.highGoodSet_card G v]
  have hLsum :
      (∑ g ∈ s.goodSetFin G hG (s.lowGoodSet G v), p g) =
        (s.lowGoods o : ℝ) * q := by
    calc
      (∑ g ∈ s.goodSetFin G hG (s.lowGoodSet G v), p g) =
          ∑ _g ∈ s.goodSetFin G hG (s.lowGoodSet G v), q := by
            apply Finset.sum_congr rfl
            intro g hg
            exact hpriceL g hg
      _ = _ := by simp [hLcard]
  have hMsum :
      (∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v), p g) =
        (s.middleGoods o : ℝ) * m := by
    calc
      (∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v), p g) =
          ∑ _g ∈ s.goodSetFin G hG (s.middleGoodSet G v), m := by
            apply Finset.sum_congr rfl
            intro g hg
            exact hpriceM g hg
      _ = _ := by simp [hMcard]
  have hHsum :
      (∑ g ∈ s.goodSetFin G hG (s.highGoodSet G v), p g) =
        (s.highGoods : ℝ) * P := by
    calc
      (∑ g ∈ s.goodSetFin G hG (s.highGoodSet G v), p g) =
          ∑ _g ∈ s.goodSetFin G hG (s.highGoodSet G v), P := by
            apply Finset.sum_congr rfl
            intro g hg
            exact hpriceH g hg
      _ = _ := by simp [hHcard]
  have hactual : s.targetRevenueFin G hG v p =
      (s.lowGoods o : ℝ) * q +
      (s.middleGoods o : ℝ) * m + (s.highGoods : ℝ) * P := by
    simp only [targetRevenueFin, hLsum, hMsum, hHsum]
  have hideal := s.targetWeightedSupply_eq o ho
  have hslope :
      (4 * (s.k : ℝ) * (o : ℝ)) * P =
      ((s.lowGoods o : ℝ) / 4 +
        (s.middleGoods o : ℝ) / 2 + (s.highGoods : ℝ)) * P := by
    rw [← hideal]
    ring
  rw [hactual, hslope]
  exact targetRevenue_priceError
    (s.lowGoods o : ℝ) (s.middleGoods o : ℝ) (s.highGoods : ℝ)
    q m P E₁ E₂ (by positivity) (by positivity) hE₁ hE₂

end ThresholdMarketScale
end FairDivision.FE.Hardness
