import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketSourcePackage
import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZRationalAnswerCodec
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketNonempty

/-!
# Rational source-market table for the FE word relation

The market utility lookup is already rational `{0,1/2,1}`; this module
exposes that table before its cast to reals. This makes the canonical
Boolean valuation-file writer available to the source reduction. It also
packages the exact special-market promises, leaving the one-unit-option
property as an explicit named premise until its role-by-role proof is
written.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The exact rational table underlying the real-valued source market. -/
noncomputable def marketValueFinRat (hG : G.IsAdmissible) :
    Fin (s.marketSize G) → Fin (s.marketSize G) → ℚ :=
  fun i j => s.marketUtility G
    ((s.buyerEquivFin G).symm i)
    ((s.goodEquivFin G hG).symm j)

/-- Casting the rational table reproduces the manuscript's market table. -/
theorem marketValueFinRat_cast (hG : G.IsAdmissible)
    (i j : Fin (s.marketSize G)) :
    (s.marketValueFinRat G hG i j : ℝ) =
      s.marketValueFin G hG i j := rfl

/-- The rational table has exactly the three manuscript utility levels. -/
theorem marketValueFinRat_threeValues (hG : G.IsAdmissible)
    (i j : Fin (s.marketSize G)) :
    s.marketValueFinRat G hG i j = 0 ∨
      s.marketValueFinRat G hG i j = 1 / 2 ∨
      s.marketValueFinRat G hG i j = 1 := by
  exact s.marketUtility_threeValues G
    ((s.buyerEquivFin G).symm i)
    ((s.goodEquivFin G hG).symm j)

/-- The listed-buyer count, hence the square-market dimension, is positive
for an admissible nonempty source graph. -/
theorem marketSize_pos (hG : G.IsAdmissible) :
    0 < s.marketSize G := by
  have hlt := s.totalListedGoods_lt_totalListedBuyers G hG
  dsimp [marketSize]
  omega

/-- With the role-specific unit-option property, the explicit rational
market meets the special promised input class of the HZ word relation. -/
theorem marketValueFinRat_sourcePromise (hG : G.IsAdmissible)
    (hunit : ∀ i : Fin (s.marketSize G),
      ∃ g : Fin (s.marketSize G),
        s.marketValueFinRat G hG i g = 1) :
    RestrictedHZThreeValuePromise (s.marketValueFinRat G hG) := by
  refine ⟨s.marketSize_pos G hG,
    s.marketValueFinRat_threeValues G hG, ?_, hunit, ?_⟩
  · simpa only [marketValueFinRat_cast] using
      s.marketValueFin_sourceClassCovered G hG
  · obtain ⟨g₀, hzero⟩ := s.exists_marketValueFin_zero_good G hG
    refine ⟨g₀, ?_⟩
    intro i
    have hreal : (s.marketValueFinRat G hG i g₀ : ℝ) = 0 := by
      simpa only [marketValueFinRat_cast] using hzero i
    exact_mod_cast hreal

end ThresholdMarketScale
end FairDivision.FE.Hardness
