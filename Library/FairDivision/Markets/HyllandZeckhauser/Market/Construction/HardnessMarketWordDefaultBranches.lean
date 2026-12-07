import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Decoding.HardnessThresholdOffsetHZWordTransform
import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphWordCodec
import Mathlib.Tactic

/-!
# Exact default branches of the public FE market word map

The finite market writer may enter its charged construction only for a
complete, admissible graph with a dimension bounded by the source
word length. These equations identify each other public input branch
with the empty output of the released semantic map.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

variable (s : ThresholdMarketScale)

/-- The circuit graph producer's rejected output is the empty
market input, which also has the public default output. -/
theorem marketWord_empty :
    thresholdGraphWordToOffsetHZMarketWord s [] = [] := by
  simp [thresholdGraphWordToOffsetHZMarketWord,
    decodeThresholdGraphPrefix, FairDivision.FE.decodeLengthPrefixedNatPrefix,
    FairDivision.FE.parseUnarySize]

/-- A graph-word decoder failure takes the released empty branch. -/
theorem marketWord_default_of_decode_none
    (bits : List Bool)
    (h : decodeThresholdGraphPrefix bits = none) :
    thresholdGraphWordToOffsetHZMarketWord s bits = [] := by
  simp [thresholdGraphWordToOffsetHZMarketWord, h]

/-- An incomplete graph word with trailing bits is rejected. -/
theorem marketWord_default_of_trailing
    (bits : List Bool) {n : ℕ}
    (G : ThresholdGraph n) (tail : List Bool)
    (htail : tail ≠ [])
    (h : decodeThresholdGraphPrefix bits =
      some ⟨n, (G, tail)⟩) :
    thresholdGraphWordToOffsetHZMarketWord s bits = [] := by
  cases tail with
  | nil => contradiction
  | cons b rest =>
      simp [thresholdGraphWordToOffsetHZMarketWord, h]

/-- The graph degree or positivity promise fails. -/
theorem marketWord_default_of_nonadmissible
    (bits : List Bool) {n : ℕ}
    (G : ThresholdGraph n)
    (hG : ¬ G.IsAdmissible)
    (h : decodeThresholdGraphPrefix bits =
      some ⟨n, (G, [])⟩) :
    thresholdGraphWordToOffsetHZMarketWord s bits = [] := by
  simp [thresholdGraphWordToOffsetHZMarketWord,
    h, hG]

/-- Even a complete admissible graph is rejected when the input-size
guard fails. -/
theorem marketWord_default_of_large_dimension
    (bits : List Bool) {n : ℕ}
    (G : ThresholdGraph n)
    (hlarge : bits.length < n)
    (h : decodeThresholdGraphPrefix bits =
      some ⟨n, (G, [])⟩) :
    thresholdGraphWordToOffsetHZMarketWord s bits = [] := by
  simp [thresholdGraphWordToOffsetHZMarketWord,
    h, Nat.not_le.mpr hlarge]

/-- Conversely, each accepted complete graph has the precise market
word used by the physical writer. -/
theorem marketWord_of_complete_admissible
    (bits : List Bool) {n : ℕ}
    (G : ThresholdGraph n)
    (hG : G.IsAdmissible)
    (hsmall : n ≤ bits.length)
    (h : decodeThresholdGraphPrefix bits =
      some ⟨n, (G, [])⟩) :
    thresholdGraphWordToOffsetHZMarketWord s bits =
      FairDivision.FE.rationalInstanceBits
        (s.marketValueFinOffset G hG) := by
  simp [thresholdGraphWordToOffsetHZMarketWord,
    h, hG, hsmall]

end FairDivision.FE.Hardness
