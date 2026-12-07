import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Decoding.HardnessThresholdOffsetAnswerBits
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Decoding.HardnessThresholdOffsetClipRAM
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessRationalEntryFromFractionRAM
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZThresholdConstantsRAM

/-!
# One complete costed FE answer coordinate

Starting from an array of decoded HZ prices and the base offset of one
vertex's 32 high goods, this fixed IMP+ program scans the minimum price,
performs the manuscript's affine normalization, clips to `[0,1]`, and
writes exactly one public FE rational answer entry. The four fixed rational
constants are preloaded in read-only registers. The next module iterates
this command over the source vertices.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds
open LiteralBitEmitterRAM

/-- A complete source-vertex coordinate decoder and FE bit writer. -/
def emitThresholdCoordinate : Com :=
  .seq (HZPriceBlockScanRAM.scanBlock "hz.price")
    (.seq affineFromMinimum
      (.seq clipResultToFraction
        RationalEntryFromFractionRAM.emitRationalEntryFromFraction))

/-- Four constant registers are not written by the coordinate program. -/
theorem coordinateConstants_frame {B N : ℕ}
    {s : ThresholdMarketScale} {σ τ : Env}
    (hr : Run B emitThresholdCoordinate σ τ N)
    (h : CoordinateConstants s σ) :
    CoordinateConstants s τ := by
  rcases h with ⟨hl, hs, hz, ho⟩
  exact ⟨value_frame hr (by decide) (by decide) (by decide) hl,
    value_frame hr (by decide) (by decide) (by decide) hs,
    value_frame hr (by decide) (by decide) (by decide) hz,
    value_frame hr (by decide) (by decide) (by decide) ho⟩

/-- The exact per-coordinate cost is a constant number of price probes,
plus two rational arithmetic calls and the actual encoded output length. -/
def coordinateInstructionBudget (s : ThresholdMarketScale)
    (M : ℕ) (q : ℚ) : ℕ :=
  81 * s.highGoods + 17 +
    (72 * M.size + 72 * (2 * M * M).size + 182) +
    144 +
    (23 * ((Equiv.intEquivNat q.num).size + q.den.size) + 30)

/-- Complete instruction and output-word specification for one vertex.
The word bound must accommodate cross-products of the affine intermediate
height `2M³`; it also bounds the emitted zigzag numerator. -/
theorem emitThresholdCoordinate_spec
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (B M : ℕ) (p : Fin (s.marketSize G) → ℚ)
    (v : Fin n)
    (hM : 1 ≤ M)
    (hB₀ : 2 * M ^ 2 + 3 < B)
    (hB₁ : 2 * (2 * M * M) ^ 2 + 3 < B)
    (hB₂ : 2 * (2 * M * M * M) ^ 2 + 3 < B)
    (hN : s.marketSize G < B)
    (hp : ∀ g, Height (p g) M)
    (hlower : Height s.lowerEndpoint M)
    (hscale : Height (2 * (s.k : ℚ)) M) :
    Spec B
      (fun σ =>
        Represents "hz.price" (List.ofFn p) σ ∧
        σ.vars "scan.base" = s.highGoodOffsetBase G v ∧
        σ.vars "scan.limit" = s.highGoods ∧
        CoordinateConstants s σ)
      emitThresholdCoordinate
      (fun σ τ =>
        τ.out = σ.out ++ bitWords
          (FairDivision.FE.rationalEntryBits
            (s.decodeThresholdOffsetRat G hG p v)) ∧
        Represents "hz.price" (List.ofFn p) τ ∧
        CoordinateConstants s τ)
      (s.coordinateInstructionBudget M
        (s.decodeThresholdOffsetRat G hG p v)) := by
  let P := s.highGroupMinimumPriceOffsetRat G hG p v
  let K : ℚ := 2 * s.k
  let R : ℚ := (P - s.lowerEndpoint) * K
  let z := s.decodeThresholdOffsetRat G hG p v
  let H := 2 * M * M * M
  have hP : Height P M :=
    s.highGroupMinimumPriceOffsetRat_height G hG p M hp v
  have hzero : Height (0 : ℚ) M :=
    height_mono 0 height_zero hM
  have hone : Height (1 : ℚ) M :=
    height_nat 1 M hM hM
  have hR : Height R H := by
    have hsub : Height (P - s.lowerEndpoint)
        (2 * M * M) :=
      height_sub P s.lowerEndpoint M M hP hlower
    simpa [R, K, H, Nat.mul_assoc] using
      height_mul (P - s.lowerEndpoint) K
        (2 * M * M) M hsub hscale
  have hH : 1 ≤ H := by
    dsimp [H]
    nlinarith
  have hzEq : z = clipUnitRat R := by
    simpa [z, R, K, P] using
      (s.decodeThresholdOffsetRat_eq_affine G hG p v)
  have hzHeight : Height z H := by
    rw [hzEq]
    exact clipUnitRat_height R H hH hR
  have hHB : H < B := by
    dsimp [H] at *
    nlinarith
  have hwriterNum : 2 * z.num.natAbs + 1 < B := by
    have hn := hzHeight.1
    have hbig : 2 * H ^ 2 + 3 < B := hB₂
    nlinarith [Nat.le_mul_self H]
  have hwriterDen : z.den < B := hzHeight.2.trans_lt hHB
  have htwo : 2 < B := by nlinarith
  intro σ ⟨hprices, hbase, hlimit, hconst⟩
  obtain ⟨υ, hscan, hpricesυ, hleftP, _⟩ :=
    s.scanHighGoodBlock_spec G hG B M p v
      hB₀ hN hp σ ⟨hprices, hbase, hlimit⟩
  have hconstυ : CoordinateConstants s υ := by
    rcases hconst with ⟨hl, hs, hz, ho⟩
    exact ⟨value_frame hscan (by decide) (by decide)
        (by decide) hl,
      value_frame hscan (by decide) (by decide)
        (by decide) hs,
      value_frame hscan (by decide) (by decide)
        (by decide) hz,
      value_frame hscan (by decide) (by decide)
        (by decide) ho⟩
  obtain ⟨θ, haffine, hresultR⟩ :=
    affineFromMinimum_spec B M P s.lowerEndpoint K
      hM hB₀ hB₁ hP hlower hscale
      υ ⟨hleftP, hconstυ.1, hconstυ.2.1⟩
  have hzeroθ : Value "threshold.zero" 0 θ :=
    value_frame haffine (by decide) (by decide)
      (by decide) hconstυ.2.2.1
  have honeθ : Value "threshold.one" 1 θ :=
    value_frame haffine (by decide) (by decide)
      (by decide) hconstυ.2.2.2
  obtain ⟨ξ, hclip, hresultZ⟩ :=
    clipResultToFraction_spec B H R hH hB₂ hR
      θ ⟨hresultR, hzeroθ, honeθ⟩
  have hresultDecoded : FractionOutput z ξ := by
    simpa only [hzEq] using hresultZ
  obtain ⟨τ, hwrite, hout⟩ :=
    RationalEntryFromFractionRAM.emitRationalEntryFromFraction_spec
      B z htwo hwriterNum hwriterDen ξ hresultDecoded
  have hrun : Run B emitThresholdCoordinate σ τ
      (s.coordinateInstructionBudget M z) := by
    simpa only [emitThresholdCoordinate,
      coordinateInstructionBudget, Nat.add_assoc] using
      hscan.seq (haffine.seq (hclip.seq hwrite))
  have hprefixOut : ξ.out = σ.out := by
    rw [hclip.out_eq (by decide),
      haffine.out_eq (by decide),
      hscan.out_eq (by decide)]
  have houtτ : τ.out = σ.out ++
      bitWords (FairDivision.FE.rationalEntryBits z) := by
    simpa only [hprefixOut] using hout
  have hrepτ : Represents "hz.price" (List.ofFn p) τ := by
    have harr : τ.arrs = σ.arrs :=
      hrun.frame_arrs_eqOn (by decide)
    simpa [Represents, harr] using hprices
  exact ⟨τ, hrun, houtτ, hrepτ,
    coordinateConstants_frame hrun hconst⟩

/-- Uniform height for every emitted rational threshold coordinate when
prices and both fixed affine constants have height at most `M`. -/
theorem thresholdCoordinate_height_uniform
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (p : Fin (s.marketSize G) → ℚ) (v : Fin n)
    (M : ℕ) (hM : 1 ≤ M)
    (hp : ∀ g, Height (p g) M)
    (hlower : Height s.lowerEndpoint M)
    (hscale : Height (2 * (s.k : ℚ)) M) :
    Height (s.decodeThresholdOffsetRat G hG p v)
      (2 * M * M * M) := by
  let P := s.highGroupMinimumPriceOffsetRat G hG p v
  let K : ℚ := 2 * s.k
  have hP : Height P M :=
    s.highGroupMinimumPriceOffsetRat_height G hG p M hp v
  have hsub : Height (P - s.lowerEndpoint)
      (2 * M * M) :=
    height_sub P s.lowerEndpoint M M hP hlower
  have hraw : Height ((P - s.lowerEndpoint) * K)
      (2 * M * M * M) := by
    simpa [Nat.mul_assoc] using
      height_mul (P - s.lowerEndpoint) K
        (2 * M * M) M hsub hscale
  have hpositive : 1 ≤ 2 * M * M * M := by
    have hmpos : 0 < M := by omega
    have : 0 < 2 * M * M * M := by positivity
    omega
  rw [s.decodeThresholdOffsetRat_eq_affine G hG p v]
  exact clipUnitRat_height _ _ hpositive hraw

/-- The variable-length rational writer is uniformly bounded by the
binary size of the arithmetic height of a decoded coordinate. -/
theorem coordinateInstructionBudget_le
    (s : ThresholdMarketScale) (M H : ℕ) (q : ℚ)
    (hq : Height q H) :
    s.coordinateInstructionBudget M q ≤
      81 * s.highGoods + 17 +
        (72 * M.size + 72 * (2 * M * M).size + 182) +
        144 + (46 * H.size + 76) := by
  have hnum : (Equiv.intEquivNat q.num).size ≤ H.size + 2 := by
    have hzigzag := FairDivision.FE.natSize_intEquivNat_le q.num
    have habs := Nat.size_le_size hq.1
    omega
  have hden : q.den.size ≤ H.size :=
    Nat.size_le_size hq.2
  unfold coordinateInstructionBudget
  omega

end ThresholdMarketScale
end FairDivision.FE.Hardness
