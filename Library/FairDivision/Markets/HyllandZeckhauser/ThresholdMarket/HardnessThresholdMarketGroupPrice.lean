import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketFin
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketRoleUtility
import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZGroupMinimum

/-!
# Groupwise minimum prices for the square threshold market

The market's tagged good role determines its entire utility column. Hence
minimum-price equalization within each good role is a specialization of the
generic restricted-HZ representative-price theorem. The square `Fin` indexing
here is a mathematical equivalence; a costed explicit serialization remains
separate.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Good-role tag after the square-market indexing equivalence. -/
noncomputable def marketGoodGroupTag (hG : G.IsAdmissible)
    (j : Fin (s.marketSize G)) : GoodRole n :=
  s.goodRole G ((s.goodEquivFin G hG).symm j)

/-- Goods of the same market role have identical utility columns. -/
theorem marketValueFin_eq_of_groupTag (hG : G.IsAdmissible)
    (i g h : Fin (s.marketSize G))
    (hrole : s.marketGoodGroupTag G hG g =
      s.marketGoodGroupTag G hG h) :
    s.marketValueFin G hG i g = s.marketValueFin G hG i h := by
  have htyped := s.marketUtility_eq_of_goodRole_eq G
    ((s.buyerEquivFin G).symm i)
    ((s.goodEquivFin G hG).symm g)
    ((s.goodEquivFin G hG).symm h)
    (by simpa only [marketGoodGroupTag] using hrole)
  dsimp only [marketValueFin]
  exact congrArg (fun q : ℚ => (q : ℝ)) htyped

/-- Lowering every good to the least price in its utility-identical role
preserves an approximate restricted HZ equilibrium of the source market. -/
theorem restrictedHZ_of_marketGroupMinimumPrice (hG : G.IsAdmissible)
    (ζ : ℝ) (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ζ (s.marketValueFin G hG) x p) :
    IsRestrictedApproxHZ ζ (s.marketValueFin G hG) x
      (hzGroupMinimumPrice (s.marketGoodGroupTag G hG) p) := by
  apply restrictedHZ_of_groupMinimumPrice ζ (s.marketValueFin G hG)
    x p (s.marketGoodGroupTag G hG) ?_ hHZ
  intro i g h hrole
  exact s.marketValueFin_eq_of_groupTag G hG i g h hrole

end ThresholdMarketScale
end FairDivision.FE.Hardness
