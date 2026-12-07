import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketOffsetLookup

/-!
# Literal bit codes for the three-value threshold market

A costed writer need not construct and normalize a rational number in every
cell. The role table chooses one of three fixed, precomputed rational codes.
These equations connect that literal-code writer to the exact public FE
instance format.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

private def zeroEntryBits : List Bool :=
  FairDivision.FE.rationalEntryBits 0

private def halfEntryBits : List Bool :=
  FairDivision.FE.rationalEntryBits (1 / 2)

private def oneEntryBits : List Bool :=
  FairDivision.FE.rationalEntryBits 1

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The code selected directly from the two role tags. This function only
compares finite vertex and role indices; it performs no rational arithmetic. -/
def marketUtilityLiteralBits (b : s.ListedBuyer G)
    (g : s.MarketGood G) : List Bool :=
  match s.buyerRole G b with
  | .lower v =>
      if s.goodRole G g = .low v then halfEntryBits
      else if s.goodRole G g = .middle v then oneEntryBits
      else zeroEntryBits
  | .upper v =>
      if s.goodRole G g = .middle v ∨
          s.goodRole G g = .upperReference v
      then halfEntryBits
      else if s.goodRole G g = .high v then oneEntryBits
      else zeroEntryBits
  | .floor v =>
      if s.goodRole G g = .low v then halfEntryBits
      else if s.goodRole G g = .middle v ∨
          s.goodRole G g = .floorReference v
      then oneEntryBits
      else zeroEntryBits
  | .wire u v =>
      if s.goodRole G g = .low u then halfEntryBits
      else if s.goodRole G g = .high v then oneEntryBits
      else zeroEntryBits
  | .floorAnchor v =>
      if s.goodRole G g = .floorReference v then oneEntryBits
      else zeroEntryBits
  | .upperAnchor v =>
      if s.goodRole G g = .upperReference v then oneEntryBits
      else zeroEntryBits

/-- Choosing the literal code by roles is extensionally the public rational
entry encoding of the manuscript's utility table. -/
theorem marketUtilityLiteralBits_eq_entryBits
    (b : s.ListedBuyer G) (g : s.MarketGood G) :
    s.marketUtilityLiteralBits G b g =
      FairDivision.FE.rationalEntryBits (s.marketUtility G b g) := by
  unfold marketUtilityLiteralBits marketUtility
  cases hrole : s.buyerRole G b <;>
    simp only [hrole] <;>
    split_ifs <;>
    simp [zeroEntryBits, halfEntryBits, oneEntryBits]

/-- A direct literal-code lookup at the explicit market ordinals agrees
with the corresponding cell of the public rational valuation bitstream. -/
theorem marketUtilityLiteralBits_at_offsets
    (hG : G.IsAdmissible)
    (i j : Fin (s.marketSize G)) :
    s.marketUtilityLiteralBits G
      ((s.buyerOffsetEquiv G).symm i)
      ((s.goodOffsetEquiv G hG).symm j) =
        FairDivision.FE.rationalEntryBits
          (s.marketValueFinOffset G hG i j) := by
  rw [s.marketUtilityLiteralBits_eq_entryBits G]
  rfl

/-- The complete emitted body can be written as a two-loop literal-code
stream, with no rational normalization inside either loop. -/
theorem marketLiteralTableBits_eq_public
    (hG : G.IsAdmissible) :
    (List.finRange (s.marketSize G)).flatMap (fun i =>
      (List.finRange (s.marketSize G)).flatMap (fun j =>
        s.marketUtilityLiteralBits G
          ((s.buyerOffsetEquiv G).symm i)
          ((s.goodOffsetEquiv G hG).symm j))) =
      FairDivision.FE.rationalTableBits
        (s.marketValueFinOffset G hG) := by
  simp only [s.marketUtilityLiteralBits_at_offsets G hG]
  rfl

/-- The full public instance file is a dimension header followed by the
literal-code table writer's output. -/
theorem marketLiteralInstanceBits_eq_public
    (hG : G.IsAdmissible) :
    FairDivision.FE.lengthPrefixedNatBits (s.marketSize G) ++
      FairDivision.FE.lengthPrefixedNatBits (s.marketSize G) ++
      (List.finRange (s.marketSize G)).flatMap (fun i =>
        (List.finRange (s.marketSize G)).flatMap (fun j =>
          s.marketUtilityLiteralBits G
            ((s.buyerOffsetEquiv G).symm i)
            ((s.goodOffsetEquiv G hG).symm j))) =
      FairDivision.FE.rationalInstanceBits
        (s.marketValueFinOffset G hG) := by
  rw [s.marketLiteralTableBits_eq_public G hG]
  rfl

end ThresholdMarketScale
end FairDivision.FE.Hardness
