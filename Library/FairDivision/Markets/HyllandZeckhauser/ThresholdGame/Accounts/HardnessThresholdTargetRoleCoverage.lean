import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketRoleUtility

/-!
# Actual approved roles for the three target groups

These are the pointwise role classifications needed to instantiate
`hzTargetGroup_revenue_eq_rolePayments` in the square threshold market.
They follow Table 2's valuation rows and remain valid with self-loops.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Only lower links, floors, and wires leaving `v` value a low target
good of `v`. -/
theorem lowTarget_nonzero_role (v : Fin n)
    (b : s.ListedBuyer G) (g : s.MarketGood G)
    (hg : s.goodRole G g = .low v)
    (hvalue : s.marketUtility G b g ≠ 0) :
    s.buyerRole G b = .lower v ∨
      s.buyerRole G b = .floor v ∨
      ∃ w : Fin n, s.buyerRole G b = .wire v w := by
  cases hrole : s.buyerRole G b <;>
    simp_all [marketUtility]

/-- Only lower links, upper buyers, and floors at `v` value a middle
target good of `v`. -/
theorem middleTarget_nonzero_role (v : Fin n)
    (b : s.ListedBuyer G) (g : s.MarketGood G)
    (hg : s.goodRole G g = .middle v)
    (hvalue : s.marketUtility G b g ≠ 0) :
    s.buyerRole G b = .lower v ∨
      s.buyerRole G b = .upper v ∨
      s.buyerRole G b = .floor v := by
  cases hrole : s.buyerRole G b <;>
    simp_all [marketUtility]

/-- Only upper buyers at `v` and wires entering `v` value a high target
good of `v`. -/
theorem highTarget_nonzero_role (v : Fin n)
    (b : s.ListedBuyer G) (g : s.MarketGood G)
    (hg : s.goodRole G g = .high v)
    (hvalue : s.marketUtility G b g ≠ 0) :
    s.buyerRole G b = .upper v ∨
      ∃ u : Fin n, s.buyerRole G b = .wire u v := by
  cases hrole : s.buyerRole G b <;>
    simp_all [marketUtility]

end ThresholdMarketScale
end FairDivision.FE.Hardness
