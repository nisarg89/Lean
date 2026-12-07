import FairDivision.Markets.HyllandZeckhauser.Market.Writer.HardnessMarketFlatDescriptorArrays

/-!
# Uniform word bounds for FE market descriptor arrays

The role codes occupy six values, all vertex fields are below the graph
size, and balancing-good owners use exactly the graph-size sentinel.
These finite facts supply the bounded-word premises of the costed
five-field reader and decision tree.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open MarketNumericDecision

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

theorem buyerTagDescriptor_kind_le
    (r : BuyerRole n) :
    (buyerTagDescriptor r).kind ≤ 5 := by
  cases r <;> simp only [buyerTagDescriptor] <;> decide

theorem goodTagDescriptor_kind_le
    (r : GoodRole n) :
    (goodTagDescriptor r).kind ≤ 5 := by
  cases r <;> simp only [goodTagDescriptor] <;> decide

theorem buyerDescriptorTable_kind_le :
    ∀ b ∈ s.buyerDescriptorTable G, b.kind ≤ 5 := by
  intro b hb
  simp only [buyerDescriptorTable, List.mem_map] at hb
  obtain ⟨i, _, rfl⟩ := hb
  exact buyerTagDescriptor_kind_le
    (s.buyerRole G ((s.buyerOffsetEquiv G).symm i))

theorem goodDescriptorTable_kind_le :
    ∀ g ∈ s.goodDescriptorTable G hG, g.kind ≤ 5 := by
  intro g hg
  simp only [goodDescriptorTable, List.mem_map] at hg
  obtain ⟨j, _, rfl⟩ := hg
  exact goodTagDescriptor_kind_le
    (s.goodRole G ((s.goodOffsetEquiv G hG).symm j))

/-- Every flattened buyer-good pair has role codes fitting one
six-value machine word. -/
theorem flatDescriptorPairs_kind_le :
    ∀ p ∈ s.flatDescriptorPairs G hG,
      p.1.kind ≤ 5 ∧ p.2.kind ≤ 5 := by
  intro p hp
  simp only [flatDescriptorPairs, List.mem_flatMap,
    List.mem_map] at hp
  obtain ⟨b, hb, g, hg, rfl⟩ := hp
  exact ⟨s.buyerDescriptorTable_kind_le G b hb,
    s.goodDescriptorTable_kind_le G hG g hg⟩

/-- All five words of each cell fit below a bound larger than both the
graph size and the fixed six role codes. -/
theorem flatDescriptorPairs_words_lt
    (B : ℕ) (hB : 6 < B) (hnB : n < B) :
    ∀ p ∈ s.flatDescriptorPairs G hG,
      p.1.kind < B ∧ p.1.owner.val < B ∧
      p.1.target.val < B ∧ p.2.kind < B ∧
      goodOwnerWord p.2.owner < B := by
  intro p hp
  obtain ⟨hb, hg⟩ := s.flatDescriptorPairs_kind_le G hG p hp
  exact ⟨by omega,
    p.1.owner.isLt.trans hnB,
    p.1.target.isLt.trans hnB,
    by omega,
    lt_of_le_of_lt (goodOwnerWord_le p.2.owner) hnB⟩

end ThresholdMarketScale
end FairDivision.FE.Hardness
