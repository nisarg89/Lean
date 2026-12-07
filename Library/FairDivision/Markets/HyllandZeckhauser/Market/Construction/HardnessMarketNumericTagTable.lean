import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketNumericRoleTag

/-!
# Numeric row-major tag table for the FE threshold market

The serializer's input array can be specified entirely with finite numeric
role descriptors. This is the point at which the constructive market's
tagged buyer and good types disappear from the output algorithm: the
per-cell lookup consists of role-code and vertex-number comparisons.

The proofs below identify that numeric array with the table already shown
to serialize to the public FE rational instance.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

/-- Numeric buyer descriptor at a row index of the market. -/
def buyerDescriptorAt (i : Fin (s.marketSize G)) :
    BuyerTagDescriptor n :=
  buyerTagDescriptor
    (s.buyerRole G ((s.buyerOffsetEquiv G).symm i))

/-- Numeric good descriptor at a column index of the market. -/
def goodDescriptorAt (j : Fin (s.marketSize G)) :
    GoodTagDescriptor n :=
  goodTagDescriptor
    (s.goodRole G ((s.goodOffsetEquiv G hG).symm j))

/-- Both descriptor arrays, in their actual serialized order. -/
def buyerDescriptorTable : List (BuyerTagDescriptor n) :=
  (List.finRange (s.marketSize G)).map
    (s.buyerDescriptorAt G)

def goodDescriptorTable : List (GoodTagDescriptor n) :=
  (List.finRange (s.marketSize G)).map
    (s.goodDescriptorAt G hG)

/-- Numeric row-major output tags, with no rational arithmetic. -/
def marketNumericTagTable : List ℕ :=
  (List.finRange (s.marketSize G)).flatMap (fun i =>
    (List.finRange (s.marketSize G)).map (fun j =>
      numericMarketTag
        (s.buyerDescriptorAt G i)
        (s.goodDescriptorAt G hG j)))

theorem buyerDescriptorTable_length :
    (s.buyerDescriptorTable G).length = s.marketSize G := by
  simp [buyerDescriptorTable]

theorem goodDescriptorTable_length :
    (s.goodDescriptorTable G hG).length = s.marketSize G := by
  simp [goodDescriptorTable]

/-- The arithmetic role selector computes exactly the semantic table that
the fixed bit emitter consumes. This is the central refinement statement
for the graph-to-tag producer. -/
theorem marketNumericTagTable_eq_marketTagTable :
    s.marketNumericTagTable G hG =
      s.marketTagTable G hG := by
  unfold marketNumericTagTable buyerDescriptorAt goodDescriptorAt
    marketTagTable
  simp_rw [s.numericMarketTag_at_offsets G hG]

theorem marketNumericTagTable_length :
    (s.marketNumericTagTable G hG).length =
      s.marketSize G * s.marketSize G := by
  rw [s.marketNumericTagTable_eq_marketTagTable G hG]
  exact s.marketTagTable_length G hG

theorem marketNumericTagTable_bounded :
    ∀ tag ∈ s.marketNumericTagTable G hG, tag ≤ 2 := by
  rw [s.marketNumericTagTable_eq_marketTagTable G hG]
  exact s.marketTagTable_bounded G hG

/-- After finite role arithmetic, the remaining output is literally the
public market valuation table in zero/one words. -/
theorem marketNumericTagTable_words_eq_public :
    MarketTagTableWriterRAM.tagTableBitWords
      (s.marketNumericTagTable G hG) =
      LiteralBitEmitterRAM.bitWords
        (FairDivision.FE.rationalTableBits
          (s.marketValueFinOffset G hG)) := by
  rw [s.marketNumericTagTable_eq_marketTagTable G hG]
  exact s.marketTagTable_words_eq_public G hG

end ThresholdMarketScale
end FairDivision.FE.Hardness
