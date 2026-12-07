import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketTagTableWordBridge

/-!
# Numeric role descriptors for the FE market writer

A costed machine can compare finite vertex numbers and one of six buyer or
good role codes. This module removes the tagged inductive constructors from
the per-cell valuation lookup and states the exact arithmetic decision table
to be implemented by the graph-to-tag array selector.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Numeric buyer data: role code, owner, and (for wires) target. -/
structure BuyerTagDescriptor (n : ℕ) where
  kind : ℕ
  owner : Fin n
  target : Fin n

/-- Numeric good data: role code and optional owning vertex. Code `5`
means a balancing good and has no owner. -/
structure GoodTagDescriptor (n : ℕ) where
  kind : ℕ
  owner : Option (Fin n)

/-- The six buyer-role codes are ordered exactly as the local market blocks. -/
def buyerTagDescriptor {n : ℕ} :
    ThresholdMarketScale.BuyerRole n → BuyerTagDescriptor n
  | .lower v => ⟨0, v, v⟩
  | .upper v => ⟨1, v, v⟩
  | .floor v => ⟨2, v, v⟩
  | .wire u v => ⟨3, u, v⟩
  | .floorAnchor v => ⟨4, v, v⟩
  | .upperAnchor v => ⟨5, v, v⟩

/-- The five listed-good blocks and the balancing tail. -/
def goodTagDescriptor {n : ℕ} :
    ThresholdMarketScale.GoodRole n → GoodTagDescriptor n
  | .low v => ⟨0, some v⟩
  | .middle v => ⟨1, some v⟩
  | .high v => ⟨2, some v⟩
  | .floorReference v => ⟨3, some v⟩
  | .upperReference v => ⟨4, some v⟩
  | .balancing => ⟨5, none⟩

/-- Six finite numeric cases, with only equality tests on role and vertex
words. The result is one of `0`, `1`, and `2`. -/
def numericMarketTag {n : ℕ}
    (b : BuyerTagDescriptor n) (g : GoodTagDescriptor n) : ℕ :=
  if b.kind = 0 then
    if g.kind = 0 ∧ g.owner = some b.owner then 1
    else if g.kind = 1 ∧ g.owner = some b.owner then 2 else 0
  else if b.kind = 1 then
    if (g.kind = 1 ∨ g.kind = 4) ∧ g.owner = some b.owner
    then 1
    else if g.kind = 2 ∧ g.owner = some b.owner then 2 else 0
  else if b.kind = 2 then
    if g.kind = 0 ∧ g.owner = some b.owner then 1
    else if (g.kind = 1 ∨ g.kind = 3) ∧
        g.owner = some b.owner then 2 else 0
  else if b.kind = 3 then
    if g.kind = 0 ∧ g.owner = some b.owner then 1
    else if g.kind = 2 ∧ g.owner = some b.target then 2 else 0
  else if b.kind = 4 then
    if g.kind = 3 ∧ g.owner = some b.owner then 2 else 0
  else
    if g.kind = 4 ∧ g.owner = some b.owner then 2 else 0

namespace ThresholdMarketScale


variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The numeric decision table is exactly the manuscript's role utility
tag for every buyer-good pair, including all balancing columns. -/
theorem numericMarketTag_eq_marketUtilityTag
    (b : s.ListedBuyer G) (g : s.MarketGood G) :
    numericMarketTag
      (buyerTagDescriptor (s.buyerRole G b))
      (goodTagDescriptor (s.goodRole G g)) =
        s.marketUtilityTag G b g := by
  cases hb : s.buyerRole G b <;>
    cases hg : s.goodRole G g <;>
    simp [numericMarketTag, buyerTagDescriptor,
      goodTagDescriptor, marketUtilityTag, hb, hg]

/-- At deterministic matrix offsets, the same numeric comparison yields
the exact tag consumed by the costed table writer. -/
theorem numericMarketTag_at_offsets
    (hG : G.IsAdmissible)
    (i j : Fin (s.marketSize G)) :
    numericMarketTag
      (buyerTagDescriptor (s.buyerRole G
        ((s.buyerOffsetEquiv G).symm i)))
      (goodTagDescriptor (s.goodRole G
        ((s.goodOffsetEquiv G hG).symm j))) =
      s.marketUtilityTag G
        ((s.buyerOffsetEquiv G).symm i)
        ((s.goodOffsetEquiv G hG).symm j) :=
  s.numericMarketTag_eq_marketUtilityTag G _ _

end ThresholdMarketScale
end FairDivision.FE.Hardness
