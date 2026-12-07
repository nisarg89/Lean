import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedFixedScalarPolynomialEnvelope
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerRawGridDirectStreamWordBound
import Lax218471Proofs.PolynomialBounds
import Mathlib.Tactic

/-!
# Polynomial word width in the actual square-source input length

The source table contains at least one bit per entry. Thus its
population `n` and its table suffix are both bounded by the canonical
source word length. Monotonicity of natural-coefficient polynomials
turns the scalar envelope into a bound in that single input length.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open Polynomial
open LiteralBitEmitterRAM
open ExpandedSourceHeadersRAM

/-- Both the source population and the rational table suffix fit in
the actual canonical source-word length. -/
theorem squareSource_components_le_length
    {n : ℕ} (u : Fin n → Fin n → ℚ) :
    let L := (FairDivision.FE.rationalInstanceBits u).length
    n ≤ L ∧
      (FairDivision.FE.rationalTableBits u).length ≤ L := by
  dsimp
  let H := (FairDivision.FE.rationalTableBits u).length
  let L := (FairDivision.FE.rationalInstanceBits u).length
  have htable : n * n ≤ H :=
    FairDivision.FE.SpernerRawGridDirectStreamWordBound.table_count_le_bits u
  have hH : H ≤ L := by
    dsimp [H, L, FairDivision.FE.rationalInstanceBits]
    simp only [List.length_append]
    omega
  have hn : n ≤ n * n := by
    by_cases hz : n = 0
    · simp [hz]
    · have hpos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hz
      calc
        n = n * 1 := by omega
        _ ≤ n * n := Nat.mul_le_mul_left n hpos
  exact ⟨hn.trans (htable.trans hH), hH⟩

/-- Literal natural-coefficient polynomial bounding the number of
bits per RAM word needed by the selected fixed-gap reducer. -/
noncomputable def expandedFixedReductionWidthPolynomial
    (ζ : ℚ) : Polynomial ℕ :=
  C 40 + C 38 *
    (expandedFixedScalarEnvelopePolynomial ζ +
      C 3 * X + C 4)

/-- Width of the IMP+ source word bound is polynomial in the actual
canonical source-word length. -/
theorem expandedFixedWordBound_width_polynomial
    {n : ℕ} (ζ : ℚ)
    (u : Fin n → Fin n → ℚ) :
    let L := (FairDivision.FE.rationalInstanceBits u).length
    Nat.size (expandedFixedWordBound ζ u) ≤
      (expandedFixedReductionWidthPolynomial ζ).eval L := by
  dsimp
  let L := (FairDivision.FE.rationalInstanceBits u).length
  let H := (FairDivision.FE.rationalTableBits u).length
  have hparts := squareSource_components_le_length u
  change n ≤ L ∧ H ≤ L at hparts
  have hmono := Lax218471Proofs.PolynomialBounds.eval_mono
    (expandedFixedScalarEnvelopePolynomial ζ) hparts.1
  have hwidth := expandedFixedWordBound_size_polynomialValue ζ u
  rw [← expandedFixedScalarEnvelopePolynomial_eval] at hwidth
  have heval :
      (expandedFixedReductionWidthPolynomial ζ).eval L =
      40 + 38 *
        ((expandedFixedScalarEnvelopePolynomial ζ).eval L +
          3 * L + 4) := by
    simp [expandedFixedReductionWidthPolynomial]
  rw [heval]
  omega

/-- The physical machine's leading length cell increases the word
width by at most a linear term in the canonical source word length. -/
noncomputable def expandedPhysicalReductionWidthPolynomial
    (ζ : ℚ) : Polynomial ℕ :=
  expandedFixedReductionWidthPolynomial ζ +
    C 3 * X + C 8

theorem physicalReductionWordBound_width_polynomial
    {n : ℕ} (ζ : ℚ)
    (u : Fin n → Fin n → ℚ) :
    let L := (FairDivision.FE.rationalInstanceBits u).length
    Nat.size (ExpandedFixedGapInitialRAM.physicalReductionWordBound ζ u) ≤
      (expandedPhysicalReductionWidthPolynomial ζ).eval L := by
  dsimp
  let L := (FairDivision.FE.rationalInstanceBits u).length
  let x := bitWords (framedSquareSourceBits u [])
  have hx : x.length = 2 * Nat.size L + 1 + L := by
    simp [x, L, framedSquareSourceBits, bitWords,
      FairDivision.FE.lengthPrefixedNatBits_length]
  have hsizeL : Nat.size L ≤ L :=
    Nat.size_le.2 L.lt_two_pow_self
  have hxbound : x.length ≤ 3 * L + 1 := by
    omega
  have hplus :=
    Lax109476Proofs.RationalSizeBounds.size_add_le
      (expandedFixedWordBound ζ u) (x.length + 2)
  have hxsize : Nat.size (x.length + 2) ≤
      x.length + 2 :=
    Nat.size_le.2 (x.length + 2).lt_two_pow_self
  have hbase := expandedFixedWordBound_width_polynomial ζ u
  have heval :
      (expandedPhysicalReductionWidthPolynomial ζ).eval L =
      (expandedFixedReductionWidthPolynomial ζ).eval L +
        3 * L + 8 := by
    simp [expandedPhysicalReductionWidthPolynomial]
  rw [heval]
  change Nat.size (expandedFixedWordBound ζ u + x.length + 2) ≤ _
  rw [Nat.add_assoc]
  change Nat.size (expandedFixedWordBound ζ u) ≤ (expandedFixedReductionWidthPolynomial ζ).eval L at hbase
  omega

end FairDivision.FE.Hardness
