import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoComparisonBudget
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoMiddleContradiction

/-!
# Claim 2 population budgets at the named market scale

The three population counts in the reverse middle-price contradiction are
bounded directly from the market's formulas.  In particular, the floor
population is at most `112k`, so its `200 C ε` charge fits inside the
separate comparison tolerance `η_ref + 25000kε`.  These are finite
arithmetic facts, independent of the eventual price and dual arguments.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The floor population is at most `112k` because outdegree is at most two. -/
theorem floorBuyerCount_le_oneHundredTwelveScale
    (hG : G.IsAdmissible) (v : Fin n) :
    (s.buyerSetFin G (s.floorBuyerSet G v)).card ≤ 112 * s.k := by
  rw [s.buyerSetFin_card G, s.floorBuyerSet_card G v]
  have ho : (G.outNeighbors v).card ≤ 2 := (hG.2.2 v).2
  have hk := s.k_lower
  have hmul := Nat.mul_le_mul_left (56 * s.k) ho
  unfold floorBuyers
  omega

/-- The upper population is at most `8k`. -/
theorem upperBuyerCount_le_eightScale
    (hG : G.IsAdmissible) (v : Fin n) :
    (s.buyerSetFin G (s.upperBuyerSet G v)).card ≤ 8 * s.k := by
  rw [s.buyerSetFin_card G, s.upperBuyerSet_card G v]
  have ho : (G.outNeighbors v).card ≤ 2 := (hG.2.2 v).2
  have hk := s.k_lower
  have hmul := Nat.mul_le_mul_left (4 * s.k) ho
  unfold upperBuyers
  omega

/-- The lower-link count is below the local upper-buyer count. -/
theorem lowerLinks_le_upperBuyers
    (hG : G.IsAdmissible) (v : Fin n) :
    s.lowerLinks (G.inNeighbors v).card ≤
      s.upperBuyers (G.outNeighbors v).card := by
  have hi : (G.inNeighbors v).card ≤ 2 := hG.2.1 v
  have ho : 1 ≤ (G.outNeighbors v).card := (hG.2.2 v).1
  have hk := s.k_lower
  have hko : s.k ≤ s.k * (G.outNeighbors v).card := by
    simpa using Nat.mul_le_mul_left s.k ho
  have hupper : 4 * s.k ≤ (4 * s.k) * (G.outNeighbors v).card := by
    simpa using Nat.mul_le_mul_left (4 * s.k) ho
  unfold lowerLinks upperBuyers
  omega

/-- The enlarged comparison tolerance absorbs both selected-population
gap charges.  The stronger smallness bounds use `kε≤10⁻⁶`, a direct
consequence of the freely shrunk source accuracy parameter. -/
theorem comparisonTolerance_populationBudgets
    (hG : G.IsAdmissible) (v : Fin n)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hscaled : (s.k : ℝ) * ε ≤ 1 / 1000000) :
    let η : ℝ := ((s.referenceTolerance : ℚ) : ℝ) +
      25000 * (s.k : ℝ) * ε
    (((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) * ε ≤ 1 / 100) ∧
    (100 * (((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) * ε) ≤ η) ∧
    (((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ) * ε ≤ 1 / 100) ∧
    (200 * (((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ) * ε) ≤ η) ∧
    ((s.lowerLinks (G.inNeighbors v).card : ℝ) * ε ≤ 1) ∧
    ((s.lowerLinks (G.inNeighbors v).card : ℝ) ≤
      (s.upperBuyers (G.outNeighbors v).card : ℝ)) := by
  dsimp only
  have hUcountNat := s.upperBuyerCount_le_eightScale G hG v
  have hFcountNat := s.floorBuyerCount_le_oneHundredTwelveScale G hG v
  have hLcountNat : s.lowerLinks (G.inNeighbors v).card ≤ 257 := by
    unfold lowerLinks
    omega
  have hcountNat := s.lowerLinks_le_upperBuyers G hG v
  have hUcount :
      ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) ≤
        8 * (s.k : ℝ) := by exact_mod_cast hUcountNat
  have hFcount :
      ((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ) ≤
        112 * (s.k : ℝ) := by exact_mod_cast hFcountNat
  have hLcount :
      (s.lowerLinks (G.inNeighbors v).card : ℝ) ≤ 257 := by
    exact_mod_cast hLcountNat
  have hcount :
      (s.lowerLinks (G.inNeighbors v).card : ℝ) ≤
        (s.upperBuyers (G.outNeighbors v).card : ℝ) := by
    exact_mod_cast hcountNat
  have hk : (1 : ℝ) ≤ (s.k : ℝ) := by
    exact_mod_cast (show 1 ≤ s.k from
      (by decide : 1 ≤ 28032).trans s.k_lower)
  have hεtiny : ε ≤ 1 / 1000000 := by
    calc
      ε = (1 : ℝ) * ε := by simp only [one_mul]
      _ ≤ (s.k : ℝ) * ε := mul_le_mul_of_nonneg_right hk hε
      _ ≤ 1 / 1000000 := hscaled
  have hUerr :
      ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) * ε ≤
        8 * (s.k : ℝ) * ε :=
    mul_le_mul_of_nonneg_right hUcount hε
  have hFerr :
      ((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ) * ε ≤
        112 * (s.k : ℝ) * ε :=
    mul_le_mul_of_nonneg_right hFcount hε
  have hLerr :
      (s.lowerLinks (G.inNeighbors v).card : ℝ) * ε ≤
        257 * ε :=
    mul_le_mul_of_nonneg_right hLcount hε
  have href : (0 : ℝ) ≤ ((s.referenceTolerance : ℚ) : ℝ) := by
    exact_mod_cast (s.floor_referenceTolerance_window).1
  have hscaledNonneg : 0 ≤ (s.k : ℝ) * ε :=
    mul_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans hk) hε
  refine ⟨?_, ?_, ?_, ?_, ?_, hcount⟩
  · calc
      (((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) * ε)
          ≤ 8 * ((s.k : ℝ) * ε) := by
            simpa only [mul_assoc] using hUerr
      _ ≤ 8 * (1 / 1000000) :=
        mul_le_mul_of_nonneg_left hscaled (by norm_num)
      _ ≤ 1 / 100 := by norm_num
  · calc
      100 * (((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) * ε)
          ≤ 100 * (8 * (s.k : ℝ) * ε) :=
            mul_le_mul_of_nonneg_left hUerr (by norm_num)
      _ = (100 * 8) * ((s.k : ℝ) * ε) := by
        simp only [mul_assoc]
      _ ≤ 25000 * ((s.k : ℝ) * ε) :=
        mul_le_mul_of_nonneg_right (by norm_num) hscaledNonneg
      _ ≤ ((s.referenceTolerance : ℚ) : ℝ) +
          25000 * (s.k : ℝ) * ε := by
        simpa only [mul_assoc] using
          (le_add_of_nonneg_left href :
            25000 * ((s.k : ℝ) * ε) ≤
              ((s.referenceTolerance : ℚ) : ℝ) +
                25000 * ((s.k : ℝ) * ε))
  · calc
      (((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ) * ε)
          ≤ 112 * ((s.k : ℝ) * ε) := by
            simpa only [mul_assoc] using hFerr
      _ ≤ 112 * (1 / 1000000) :=
        mul_le_mul_of_nonneg_left hscaled (by norm_num)
      _ ≤ 1 / 100 := by norm_num
  · calc
      200 * (((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ) * ε)
          ≤ 200 * (112 * (s.k : ℝ) * ε) :=
            mul_le_mul_of_nonneg_left hFerr (by norm_num)
      _ = (200 * 112) * ((s.k : ℝ) * ε) := by
        simp only [mul_assoc]
      _ ≤ 25000 * ((s.k : ℝ) * ε) :=
        mul_le_mul_of_nonneg_right (by norm_num) hscaledNonneg
      _ ≤ ((s.referenceTolerance : ℚ) : ℝ) +
          25000 * (s.k : ℝ) * ε := by
        simpa only [mul_assoc] using
          (le_add_of_nonneg_left href :
            25000 * ((s.k : ℝ) * ε) ≤
              ((s.referenceTolerance : ℚ) : ℝ) +
                25000 * ((s.k : ℝ) * ε))
  · calc
      (s.lowerLinks (G.inNeighbors v).card : ℝ) * ε ≤
          257 * ε := hLerr
      _ ≤ 257 * (1 / 1000000) :=
        mul_le_mul_of_nonneg_left hεtiny (by norm_num)
      _ ≤ 1 := by norm_num

end ThresholdMarketScale
end FairDivision.FE.Hardness
