import FairDivision.Markets.HyllandZeckhauser.Support.HardnessThreeValueBitEmitterRAM

/-!
# Constant-time value tags for the FE threshold market

The market emitter computes a natural tag for a cell from its two finite
role labels. Tag `0` means value zero, tag `1` means one half, and tag `2`
means one. This lookup contains no rational arithmetic or normalization.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Three-valued market lookup in natural-word form. -/
def marketUtilityTag (b : s.ListedBuyer G)
    (g : s.MarketGood G) : ℕ :=
  match s.buyerRole G b with
  | .lower v =>
      if s.goodRole G g = .low v then 1
      else if s.goodRole G g = .middle v then 2 else 0
  | .upper v =>
      if s.goodRole G g = .middle v ∨
          s.goodRole G g = .upperReference v
      then 1
      else if s.goodRole G g = .high v then 2 else 0
  | .floor v =>
      if s.goodRole G g = .low v then 1
      else if s.goodRole G g = .middle v ∨
          s.goodRole G g = .floorReference v
      then 2 else 0
  | .wire u v =>
      if s.goodRole G g = .low u then 1
      else if s.goodRole G g = .high v then 2 else 0
  | .floorAnchor v =>
      if s.goodRole G g = .floorReference v then 2 else 0
  | .upperAnchor v =>
      if s.goodRole G g = .upperReference v then 2 else 0

/-- The role lookup always fits the fixed writer's three branches. -/
theorem marketUtilityTag_le_two
    (b : s.ListedBuyer G) (g : s.MarketGood G) :
    s.marketUtilityTag G b g ≤ 2 := by
  unfold marketUtilityTag
  cases hrole : s.buyerRole G b <;>
    simp only [hrole] <;>
    split_ifs <;> omega

/-- Selecting a literal code from the role tag is exactly the market's
public rational entry code. -/
theorem marketUtilityTag_entryBits
    (b : s.ListedBuyer G) (g : s.MarketGood G) :
    ThreeValueBitEmitterRAM.entryBits (s.marketUtilityTag G b g) =
      FairDivision.FE.rationalEntryBits (s.marketUtility G b g) := by
  unfold marketUtilityTag marketUtility
  cases hrole : s.buyerRole G b <;>
    simp only [hrole] <;>
    split_ifs <;> simp [ThreeValueBitEmitterRAM.entryBits]

/-- The tag at an explicit matrix coordinate is the code for the exact
valuation-table entry at that coordinate. -/
theorem marketUtilityTag_at_offsets
    (hG : G.IsAdmissible)
    (i j : Fin (s.marketSize G)) :
    ThreeValueBitEmitterRAM.entryBits
      (s.marketUtilityTag G
        ((s.buyerOffsetEquiv G).symm i)
        ((s.goodOffsetEquiv G hG).symm j)) =
      FairDivision.FE.rationalEntryBits
        (s.marketValueFinOffset G hG i j) := by
  rw [s.marketUtilityTag_entryBits G]
  rfl

end ThresholdMarketScale
end FairDivision.FE.Hardness
