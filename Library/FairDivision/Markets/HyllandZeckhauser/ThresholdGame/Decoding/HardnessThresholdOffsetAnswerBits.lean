import FairDivision.Markets.HyllandZeckhauser.Support.HardnessRationalHeightMinMax
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Decoding.HardnessThresholdOffsetPriceWordProjection
import ArithmeticPrograms.Rational.RationalEntryOutputBits
import Lax109476Proofs.RationalArithmeticBounds

/-!
# Arithmetic and output-bit bounds for the price decoder

The minimum price is one reported price, so its numerator and denominator
remain within the answer's price height. The manuscript decoder then uses
one subtraction, one division by a fixed scale gap, and clipping to `[0,1]`.
This bounds every emitted rational coordinate and its actual FE Boolean
encoding. A machine-level parser and writer can use these bounds for its word
width.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax109476Proofs.RationalArithmeticBounds

/-- A positive common bound for the two fixed rational constants used by
the high-price threshold decoder. -/
def decoderEndpointHeight (s : ThresholdMarketScale) : ℕ :=
  1 + s.lowerEndpoint.num.natAbs + s.lowerEndpoint.den +
    (s.upperEndpoint - s.lowerEndpoint).num.natAbs +
    (s.upperEndpoint - s.lowerEndpoint).den

theorem one_le_decoderEndpointHeight (s : ThresholdMarketScale) :
    1 ≤ s.decoderEndpointHeight := by
  unfold decoderEndpointHeight
  omega

theorem lowerEndpoint_height (s : ThresholdMarketScale) :
    Height s.lowerEndpoint s.decoderEndpointHeight := by
  unfold Height decoderEndpointHeight
  constructor <;> omega

theorem endpointGap_height (s : ThresholdMarketScale) :
    Height (s.upperEndpoint - s.lowerEndpoint)
      s.decoderEndpointHeight := by
  unfold Height decoderEndpointHeight
  constructor <;> omega

/-- Clipping cannot increase a common rational height bound. -/
theorem clipUnitRat_height (q : ℚ) (H : ℕ)
    (hH : 1 ≤ H) (hq : Height q H) :
    Height (clipUnitRat q) H := by
  have hzero : Height (0 : ℚ) H :=
    height_mono 0 height_zero hH
  have hone : Height (1 : ℚ) H :=
    height_nat 1 H hH hH
  exact height_max 0 (min 1 q) H hzero
    (height_min 1 q H hone hq)

/-- The finite high-good minimum is attained at one reported price.
Thus a uniform input-price height is inherited without a factor for the
number of goods in the group. -/
theorem highGroupMinimumPriceOffsetRat_height
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (p : Fin (s.marketSize G) → ℚ) (M : ℕ)
    (hp : ∀ g, Height (p g) M) (v : Fin n) :
    Height (s.highGroupMinimumPriceOffsetRat G hG p v) M := by
  let tag := s.marketGoodGroupTagOffset G hG
  let rep := (s.goodOffsetEquiv G hG) (s.highGoodRepresentative G v)
  obtain ⟨g, _, hg⟩ :=
    Finset.exists_mem_eq_inf'
      (s := hzGoodGroup tag rep)
      (hzGoodGroup_nonempty tag rep) p
  change Height (hzGroupMinimumPriceRatFinset tag p rep) M
  rw [hzGroupMinimumPriceRatFinset, hg]
  exact hp g

/-- One decoded coordinate has rational height bounded by a fixed
quadratic expression in the endpoint constant and reported price height. -/
theorem decodeThresholdOffsetRat_height
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (p : Fin (s.marketSize G) → ℚ) (M : ℕ)
    (hM : 1 ≤ M) (hp : ∀ g, Height (p g) M)
    (v : Fin n) :
    Height (s.decodeThresholdOffsetRat G hG p v)
      (2 * M * s.decoderEndpointHeight *
        s.decoderEndpointHeight) := by
  let E := s.decoderEndpointHeight
  let P := s.highGroupMinimumPriceOffsetRat G hG p v
  have hE : 1 ≤ E := s.one_le_decoderEndpointHeight
  have hP : Height P M :=
    s.highGroupMinimumPriceOffsetRat_height G hG p M hp v
  have hsub : Height (P - s.lowerEndpoint) (2 * M * E) :=
    height_sub P s.lowerEndpoint M E hP
      (s.lowerEndpoint_height)
  have hratio : Height
      ((P - s.lowerEndpoint) /
        (s.upperEndpoint - s.lowerEndpoint))
      (2 * M * E * E) :=
    height_div _ _ (2 * M * E) E hsub
      (s.endpointGap_height)
  have hH : 1 ≤ 2 * M * E * E := by
    have hpositive : 0 < 2 * M * E * E := by positivity
    omega
  change Height
    (clipUnitRat ((P - s.lowerEndpoint) /
      (s.upperEndpoint - s.lowerEndpoint)))
    (2 * M * E * E)
  exact clipUnitRat_height _ _ hH hratio

/-- Each actual output entry has a binary length linear in the bit length
of the computed height bound. -/
theorem decodeThresholdOffsetRat_entry_length_le
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (p : Fin (s.marketSize G) → ℚ) (M : ℕ)
    (hM : 1 ≤ M) (hp : ∀ g, Height (p g) M)
    (v : Fin n) :
    (FairDivision.FE.rationalEntryBits
      (s.decodeThresholdOffsetRat G hG p v)).length ≤
      7 + 6 * Nat.size
        (2 * M * s.decoderEndpointHeight *
          s.decoderEndpointHeight) := by
  let H := 2 * M * s.decoderEndpointHeight *
    s.decoderEndpointHeight
  have hheight : Height
      (s.decodeThresholdOffsetRat G hG p v) H :=
    s.decodeThresholdOffsetRat_height G hG p M hM hp v
  have hcode := FairDivision.FE.rationalEntryBits_length_le_arithmetic
    (s.decodeThresholdOffsetRat G hG p v)
  have hn := Nat.size_le_size hheight.1
  have hd := Nat.size_le_size hheight.2
  dsimp [H] at hn hd
  omega

/-- The complete price-derived threshold answer has one rational entry per
source vertex, with a polynomial bit budget for a fixed market scale. -/
theorem thresholdAnswerBits_offset_length_le
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (p : Fin (s.marketSize G) → ℚ) (M : ℕ)
    (hM : 1 ≤ M) (hp : ∀ g, Height (p g) M) :
    (thresholdAnswerBits (s.decodeThresholdOffsetRat G hG p)).length ≤
      n * (7 + 6 * Nat.size
        (2 * M * s.decoderEndpointHeight *
          s.decoderEndpointHeight)) := by
  let z := s.decodeThresholdOffsetRat G hG p
  let C := 7 + 6 * Nat.size
    (2 * M * s.decoderEndpointHeight * s.decoderEndpointHeight)
  have hentry : ∀ v : Fin n,
      (FairDivision.FE.rationalEntryBits (z v)).length ≤ C := by
    intro v
    exact s.decodeThresholdOffsetRat_entry_length_le
      G hG p M hM hp v
  have hlist (xs : List ℚ)
      (hx : ∀ q ∈ xs,
        (FairDivision.FE.rationalEntryBits q).length ≤ C) :
      (FairDivision.FE.rationalEntriesBits xs).length ≤
        xs.length * C := by
    induction xs with
    | nil => simp [FairDivision.FE.rationalEntriesBits]
    | cons q rest ih =>
        have hq := hx q (by simp)
        have hrest : ∀ r ∈ rest,
            (FairDivision.FE.rationalEntryBits r).length ≤ C := by
          intro r hr
          exact hx r (by simp [hr])
        have htail := ih hrest
        simp only [FairDivision.FE.rationalEntriesBits,
          List.flatMap_cons, List.length_append, List.length_cons,
          Nat.add_mul, one_mul] at htail ⊢
        omega
  have hmem : ∀ q ∈ List.ofFn z,
      (FairDivision.FE.rationalEntryBits q).length ≤ C := by
    intro q hq
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hq
    exact hentry v
  simpa [thresholdAnswerBits] using hlist (List.ofFn z) hmem

end ThresholdMarketScale
end FairDivision.FE.Hardness
