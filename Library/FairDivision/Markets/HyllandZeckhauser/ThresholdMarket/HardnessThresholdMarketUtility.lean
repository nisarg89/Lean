import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketTypes

/-!
# Three-valued utility table for the source threshold market

Buyers and goods are represented by tagged finite populations. Their ordinal
indices distinguish agents and goods within a group; utility depends only on
the buyer role and good group. The table implements the six rows of Table 2
in Panageas--Shein--Taherijam--Vazirani at the fixed common value `a=1/2`.
All unlisted pairs, including balancing goods, have utility zero.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

inductive BuyerRole (n : ℕ) where
  | lower (v : Fin n)
  | upper (v : Fin n)
  | floor (v : Fin n)
  | wire (source target : Fin n)
  | floorAnchor (v : Fin n)
  | upperAnchor (v : Fin n)

inductive GoodRole (n : ℕ) where
  | low (v : Fin n)
  | middle (v : Fin n)
  | high (v : Fin n)
  | floorReference (v : Fin n)
  | upperReference (v : Fin n)
  | balancing
  deriving DecidableEq

/-- Forget a buyer's ordinal while retaining its role and, for a wire,
its actual source edge. -/
def buyerRole : s.ListedBuyer G → BuyerRole n
  | ⟨v, .inl _⟩ => .lower v
  | ⟨v, .inr (.inl _)⟩ => .upper v
  | ⟨v, .inr (.inr (.inl _))⟩ => .floor v
  | ⟨v, .inr (.inr (.inr (.inl (_, w))))⟩ => .wire v w.1
  | ⟨v, .inr (.inr (.inr (.inr (.inl _))))⟩ => .floorAnchor v
  | ⟨v, .inr (.inr (.inr (.inr (.inr _))))⟩ => .upperAnchor v

/-- Forget a good's ordinal, retaining the owning vertex and group. -/
def goodRole : s.MarketGood G → GoodRole n
  | .inr _ => .balancing
  | .inl ⟨v, .inl _⟩ => .low v
  | .inl ⟨v, .inr (.inl _)⟩ => .middle v
  | .inl ⟨v, .inr (.inr (.inl _))⟩ => .high v
  | .inl ⟨v, .inr (.inr (.inr (.inl _)))⟩ => .floorReference v
  | .inl ⟨v, .inr (.inr (.inr (.inr _)))⟩ => .upperReference v

/-- The explicit `{0,1/2,1}` utility lookup, with all absent entries zero. -/
def marketUtility (b : s.ListedBuyer G) (g : s.MarketGood G) : ℚ :=
  match s.buyerRole G b with
  | .lower v =>
      if s.goodRole G g = .low v then 1 / 2
      else if s.goodRole G g = .middle v then 1 else 0
  | .upper v =>
      if s.goodRole G g = .middle v ∨ s.goodRole G g = .upperReference v
      then 1 / 2
      else if s.goodRole G g = .high v then 1 else 0
  | .floor v =>
      if s.goodRole G g = .low v then 1 / 2
      else if s.goodRole G g = .middle v ∨
          s.goodRole G g = .floorReference v then 1 else 0
  | .wire u v =>
      if s.goodRole G g = .low u then 1 / 2
      else if s.goodRole G g = .high v then 1 else 0
  | .floorAnchor v =>
      if s.goodRole G g = .floorReference v then 1 else 0
  | .upperAnchor v =>
      if s.goodRole G g = .upperReference v then 1 else 0

/-- Every table entry is one of the paper's prescribed three utility values. -/
theorem marketUtility_threeValues (b : s.ListedBuyer G)
    (g : s.MarketGood G) :
    s.marketUtility G b g = 0 ∨
      s.marketUtility G b g = 1 / 2 ∨
      s.marketUtility G b g = 1 := by
  unfold marketUtility
  cases hrole : s.buyerRole G b <;>
    simp only [hrole] <;>
    split_ifs <;> simp

/-- No buyer values any balancing good. -/
theorem marketUtility_balancing_zero (b : s.ListedBuyer G)
    (i : Fin (s.balancingGoodsCount G)) :
    s.marketUtility G b (.inr i) = 0 := by
  unfold marketUtility
  cases hrole : s.buyerRole G b <;> simp [goodRole, hrole]

end ThresholdMarketScale
end FairDivision.FE.Hardness
