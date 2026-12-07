import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZPriceBlockFold
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Decoding.HardnessThresholdOffsetPriceWordProjection
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Decoding.HardnessThresholdOffsetHZWordTransform

/-!
# Complete price-block traversal for the FE answer decoder

The manuscript's answer map has a particularly simple implementation in the
prefix-block market numbering. After validating and skipping the allocation
field, it reads the price vector. For each source vertex, it inspects its
contiguous block of 32 high-good prices, keeps their minimum, performs the
fixed affine normalization and unit clipping, and emits one rational entry.

The equalities in this module cover every accepted HZ answer word, including
noncanonical encodings accepted by the parser. Malformed words are rejected
by exactly the same complete-stream parser as the semantic reduction.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

/-- The price at the explicit natural offset `base + t` is exactly the price
of the named `t`-th high good. The index bound follows from the offset
bijection itself, so the implementation never probes beyond the market. -/
theorem highBlockPrice_eq_offset
    (p : Fin (s.marketSize G) → ℚ) (v : Fin n)
    (t : Fin s.highGoods) :
    s.highBlockPrice G hG p v t =
      p ⟨s.highGoodOffsetBase G v + t.val,
        by
          have h := ((s.goodOffsetEquiv G hG)
            (.inl ⟨v, .inr (.inr (.inl t))⟩)).isLt
          rwa [s.goodOffsetEquiv_high_val G hG v t] at h⟩ := by
  unfold highBlockPrice
  congr 1
  apply Fin.ext
  exact s.goodOffsetEquiv_high_val G hG v t

/-- The sequential 32-probe price minimum, with the first price as the
initial accumulator. The first price is probed again at loop index zero;
this harmless duplicate makes the loop invariant uniform at all 32 steps. -/
def highBlockMinimumByScan
    (p : Fin (s.marketSize G) → ℚ) (v : Fin n) : ℚ :=
  pricePrefixMinimum
    (fun i => s.highBlockPrice G hG p v
      ⟨i % s.highGoods,
        Nat.mod_lt i (by norm_num [highGoods])⟩)
    (s.highBlockPrice G hG p v
      ⟨0, by norm_num [highGoods]⟩)
    s.highGoods

/-- The sequential scanner computes the exact finite group minimum in the
manuscript's threshold decoder. -/
theorem highBlockMinimumByScan_eq
    (p : Fin (s.marketSize G) → ℚ) (v : Fin n) :
    s.highBlockMinimumByScan G hG p v =
      s.highGroupMinimumPriceOffsetRat G hG p v := by
  exact (s.highGroupMinimumPriceOffsetRat_eq_prefixFold
    G hG p v).symm

/-- The arithmetic performed after scanning one vertex's price block. -/
def scanThresholdCoordinate
    (p : Fin (s.marketSize G) → ℚ) (v : Fin n) : ℚ :=
  clipUnitRat ((s.highBlockMinimumByScan G hG p v -
    s.lowerEndpoint) / (s.upperEndpoint - s.lowerEndpoint))

/-- Per-coordinate equality, including exact rational normalization and
clipping. -/
theorem scanThresholdCoordinate_eq
    (p : Fin (s.marketSize G) → ℚ) (v : Fin n) :
    s.scanThresholdCoordinate G hG p v =
      s.decodeThresholdOffsetRat G hG p v := by
  simp [scanThresholdCoordinate, decodeThresholdOffsetRat,
    s.highBlockMinimumByScan_eq G hG p v]

/-- The output tape after all vertex blocks have been traversed in order. -/
def scanThresholdAnswerBits
    (p : Fin (s.marketSize G) → ℚ) : List Bool :=
  FairDivision.FE.rationalEntriesBits
    (List.ofFn (s.scanThresholdCoordinate G hG p))

/-- The complete 32-probe-per-vertex traversal emits precisely the public
FE threshold-answer encoding. -/
theorem scanThresholdAnswerBits_eq
    (p : Fin (s.marketSize G) → ℚ) :
    s.scanThresholdAnswerBits G hG p =
      thresholdAnswerBits (s.decodeThresholdOffsetRat G hG p) := by
  have hcoord : s.scanThresholdCoordinate G hG p =
      s.decodeThresholdOffsetRat G hG p := by
    funext v
    exact s.scanThresholdCoordinate_eq G hG p v
  simp [scanThresholdAnswerBits, thresholdAnswerBits, hcoord]

/-- Total price-stream decoder with an explicit block traversal. -/
def scanThresholdAnswerOfHZWord
    (hzAnswerWord : List Bool) : Option (List Bool) := do
  let p ← decodeHZPricesOnly (s.marketSize G) hzAnswerWord
  pure (s.scanThresholdAnswerBits G hG p)

/-- Implementation equality holds on all Boolean words. In particular,
invalid HZ records cannot trigger a spurious threshold answer. -/
theorem scanThresholdAnswerOfHZWord_eq
    (hzAnswerWord : List Bool) :
    s.scanThresholdAnswerOfHZWord G hG hzAnswerWord =
      s.thresholdAnswerWordOfHZOffset G hG hzAnswerWord := by
  rw [← s.thresholdAnswerWordOfHZPriceStreamOffset_eq
    G hG hzAnswerWord]
  unfold scanThresholdAnswerOfHZWord
    thresholdAnswerWordOfHZPriceStreamOffset
  cases h : decodeHZPricesOnly (s.marketSize G) hzAnswerWord with
  | none => simp [h]
  | some p => simp [h, s.scanThresholdAnswerBits_eq G hG p]

/-- The manuscript's all-answer implication applies directly to the
sequential price-block decoder. -/
theorem scanThresholdAnswerOfHZWord_sound
    (ζ : ℚ) (hzAnswerWord : List Bool)
    (hanswer : IsRestrictedHZAnswerWordFor ζ
      (s.marketValueFinOffset G hG) hzAnswerWord)
    (hlocal : ∀ (x : Fin (s.marketSize G) →
        Fin (s.marketSize G) → ℚ)
      (p : Fin (s.marketSize G) → ℚ),
      IsRestrictedApproxHZRational (ζ : ℝ)
        (s.marketValueFin G hG) x p →
      ∀ v : Fin n,
        s.LocalThresholdImplications G hG
          (thresholdTolerance : ℝ) (fun g => (p g : ℝ)) v) :
    ∃ thresholdAnswerWord : List Bool,
      s.scanThresholdAnswerOfHZWord G hG hzAnswerWord =
        some thresholdAnswerWord ∧
      thresholdWordRelation (thresholdGraphBits G)
        thresholdAnswerWord := by
  rw [s.scanThresholdAnswerOfHZWord_eq G hG]
  exact s.thresholdAnswerWordOfHZOffset_sound
    G hG ζ hzAnswerWord hanswer hlocal

/-- On a canonical graph word, the total reduction's answer map is exactly
this price-block traversal, with malformed HZ words mapped to the empty
word as specified by the total map. -/
theorem offsetHZToThresholdAnswerWord_eq_scan
    (hzAnswerWord : List Bool) :
    offsetHZToThresholdAnswerWord s
      (thresholdGraphBits G, hzAnswerWord) =
      (s.scanThresholdAnswerOfHZWord G hG hzAnswerWord).getD [] := by
  rw [offsetHZToThresholdAnswerWord_on_canonical s G hG,
    s.scanThresholdAnswerOfHZWord_eq G hG]

/-- The exact number of candidate price probes in this traversal is
`32n`; this is independent of the quadratic number of market goods. -/
def scanPriceProbeCount : ℕ :=
  ∑ _v : Fin n, s.highGoods

theorem scanPriceProbeCount_eq :
    s.scanPriceProbeCount (n:=n) = 32 * n := by
  simp [scanPriceProbeCount, highGoods, Nat.mul_comm]

end ThresholdMarketScale
end FairDivision.FE.Hardness
