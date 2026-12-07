import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketTagTableWriterRAM
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketOffsetLookup

/-!
# From the represented role-tag array to the public FE market file

The tag array is laid out in the same row-major order as the rational
valuation table. This leaf proves that the costed tag writer's natural
zero/one output tape is exactly the public Boolean table bitstream after
the fixed Boolean-to-word representation.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open MarketTagTableWriterRAM LiteralBitEmitterRAM

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

/-- Every matrix coordinate contributes one direct finite-role tag. -/
def marketTagTable : List ℕ :=
  (List.finRange (s.marketSize G)).flatMap (fun i =>
    (List.finRange (s.marketSize G)).map (fun j =>
      s.marketUtilityTag G
        ((s.buyerOffsetEquiv G).symm i)
        ((s.goodOffsetEquiv G hG).symm j)))

private theorem tagWords_flatMap {α : Type*}
    (l : List α) (f : α → List ℕ) :
    tagTableBitWords (l.flatMap f) =
      l.flatMap (fun x => tagTableBitWords (f x)) := by
  simpa only [tagTableBitWords] using
    (List.flatMap_assoc (l := l) (f := f)
      (g := fun tag => bitWords (ThreeValueBitEmitterRAM.entryBits tag)))

private theorem tagWords_map {α : Type*}
    (l : List α) (f : α → ℕ) :
    tagTableBitWords (l.map f) =
      l.flatMap (fun x => bitWords
        (ThreeValueBitEmitterRAM.entryBits (f x))) := by
  simpa only [tagTableBitWords] using
    (List.flatMap_map f
      (fun tag => bitWords (ThreeValueBitEmitterRAM.entryBits tag)) l)

private theorem bitWords_flatMap {α : Type*}
    (l : List α) (f : α → List Bool) :
    bitWords (l.flatMap f) =
      l.flatMap (fun x => bitWords (f x)) := by
  simpa only [bitWords] using
    (List.map_flatMap (l := l) (g := f) (f := bitWord))

/-- Every represented entry is one of the three tags accepted by the
fixed IMP+ cell writer. -/
theorem marketTagTable_bounded :
    ∀ tag ∈ s.marketTagTable G hG, tag ≤ 2 := by
  intro tag htag
  simp only [marketTagTable, List.mem_flatMap, List.mem_map] at htag
  obtain ⟨i, _, j, _, rfl⟩ := htag
  exact s.marketUtilityTag_le_two G _ _

/-- The represented array has exactly one tag per buyer-good pair. -/
theorem marketTagTable_length :
    (s.marketTagTable G hG).length =
      s.marketSize G * s.marketSize G := by
  simp [marketTagTable, List.length_flatMap]

/-- The tag-table writer's output words are the public rational-table bits,
with each Boolean bit represented by its natural zero/one word. -/
theorem marketTagTable_words_eq_public :
    tagTableBitWords (s.marketTagTable G hG) =
      bitWords (FairDivision.FE.rationalTableBits
        (s.marketValueFinOffset G hG)) := by
  unfold marketTagTable FairDivision.FE.rationalTableBits
  rw [tagWords_flatMap]
  simp_rw [tagWords_map]
  rw [bitWords_flatMap]
  simp_rw [bitWords_flatMap]
  simp_rw [s.marketUtilityTag_at_offsets G hG]

/-- A successful full-prefix table-writer run produces exactly the public
FE market body, in natural zero/one output words. -/
theorem marketTagTableWriter_public_body
    (B : ℕ) (hB : 2 < B)
    (hsize : s.marketSize G * s.marketSize G < B)
    (σ : Lax808846Proofs.Imp.Env)
    (harr : σ.arrs "market.tags" = s.marketTagTable G hG)
    (hcount : σ.vars "table.count" =
      s.marketSize G * s.marketSize G) :
    ∃ τ, Lax808846Proofs.Reasoning.Run B
        (MarketTagTableWriterRAM.emitTagPrefix "market.tags")
        σ τ
        ((20 + 2 * threeValueEntryBitBudget) *
          (s.marketSize G * s.marketSize G) + 6) ∧
      τ.out = σ.out ++ bitWords
        (FairDivision.FE.rationalTableBits
          (s.marketValueFinOffset G hG)) := by
  have hlen := s.marketTagTable_length G hG
  obtain ⟨τ, hr, hout, _, _⟩ :=
    MarketTagTableWriterRAM.emitTagPrefix_spec B
      (s.marketSize G * s.marketSize G) "market.tags"
      (s.marketTagTable G hG) hB hsize
      (by omega) (s.marketTagTable_bounded G hG)
      σ ⟨harr, hcount⟩
  refine ⟨τ, hr, ?_⟩
  rw [← hlen, List.take_length, s.marketTagTable_words_eq_public G hG] at hout
  exact hout

end ThresholdMarketScale
end FairDivision.FE.Hardness
