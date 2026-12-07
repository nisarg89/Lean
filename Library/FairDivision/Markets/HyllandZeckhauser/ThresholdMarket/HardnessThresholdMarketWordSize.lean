import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketUnitOption
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketLinearSize
import ArithmeticPrograms.Rational.RationalTableBitstream
import Mathlib.Data.Nat.Size

/-!
# Output-bit budget for the three-value threshold market

Every valuation entry is one of three fixed rationals. Their maximum
self-delimiting code length is a constant. The square market has at most a
fixed-scale linear number of agents in the graph size, so its explicit
rational valuation word has a quadratic bit budget. This is a size bound,
not a running-time proof for constructing the word.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Maximum code length of the three allowed source utility values. -/
def threeValueEntryBitBudget : ℕ :=
  max (FairDivision.FE.rationalEntryBitCost 0)
    (max (FairDivision.FE.rationalEntryBitCost (1 / 2))
      (FairDivision.FE.rationalEntryBitCost 1))

/-- Each fixed-alphabet rational uses at most the common entry budget. -/
theorem threeValueEntryBitCost_le (q : ℚ)
    (hq : q = 0 ∨ q = 1 / 2 ∨ q = 1) :
    FairDivision.FE.rationalEntryBitCost q ≤
      threeValueEntryBitBudget := by
  rcases hq with hzero | hhalf | hone
  · subst q
    exact le_max_left _ _
  · subst q
    exact (le_max_left _ _).trans (le_max_right _ _)
  · subst q
    exact (le_max_right _ _).trans (le_max_right _ _)

/-- A square three-value table has at most one fixed-cost entry per cell. -/
theorem threeValueTableBitCost_le {A : ℕ}
    (u : Fin A → Fin A → ℚ)
    (hthree : ∀ i g, u i g = 0 ∨
      u i g = 1 / 2 ∨ u i g = 1) :
    FairDivision.FE.tableEntryCost
      FairDivision.FE.rationalEntryBitCost u ≤
        A * A * threeValueEntryBitBudget := by
  unfold FairDivision.FE.tableEntryCost
  calc
    (∑ i : Fin A, ∑ g : Fin A,
      FairDivision.FE.rationalEntryBitCost (u i g)) ≤
        ∑ _i : Fin A, ∑ _g : Fin A,
          threeValueEntryBitBudget := by
            apply Finset.sum_le_sum
            intro i _
            apply Finset.sum_le_sum
            intro g _
            exact threeValueEntryBitCost_le (u i g) (hthree i g)
    _ = A * A * threeValueEntryBitBudget := by
      simp [mul_assoc]

/-- Exact-format square market word has a quadratic bit budget in its
number of agents. -/
theorem threeValueMarketWord_length_le {A : ℕ}
    (u : Fin A → Fin A → ℚ)
    (hthree : ∀ i g, u i g = 0 ∨
      u i g = 1 / 2 ∨ u i g = 1) :
    (FairDivision.FE.rationalInstanceBits u).length ≤
      4 * Nat.size A + 2 +
        A * A * threeValueEntryBitBudget := by
  rw [FairDivision.FE.rationalInstanceBits_length]
  have hentries := threeValueTableBitCost_le u hthree
  omega

namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- For each fixed scale, the actual emitted threshold-market word has an
explicit quadratic bound in the number of graph vertices. -/
theorem thresholdMarketWord_length_le_quadratic
    (hG : G.IsAdmissible) :
    let B := s.perVertexBuyerBound
    let A := s.marketSize G
    (FairDivision.FE.rationalInstanceBits
      (s.marketValueFinRat G hG)).length ≤
      4 * (n * B) + 2 +
        ((n * B) * (n * B)) * threeValueEntryBitBudget := by
  dsimp only
  let A := s.marketSize G
  let B := s.perVertexBuyerBound
  have hA : A ≤ n * B := s.marketSize_le_linear G hG
  have hsize : Nat.size A ≤ A :=
    Nat.size_le.2 A.lt_two_pow_self
  have hsq : A * A ≤ (n * B) * (n * B) :=
    Nat.mul_le_mul hA hA
  have hsqCost : A * A * threeValueEntryBitBudget ≤
      ((n * B) * (n * B)) * threeValueEntryBitBudget :=
    Nat.mul_le_mul_right _ hsq
  have hword := threeValueMarketWord_length_le
    (s.marketValueFinRat G hG)
    (s.marketValueFinRat_threeValues G hG)
  exact hword.trans (Nat.add_le_add
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (hsize.trans hA)) 2)
    hsqCost)

end ThresholdMarketScale
end FairDivision.FE.Hardness
