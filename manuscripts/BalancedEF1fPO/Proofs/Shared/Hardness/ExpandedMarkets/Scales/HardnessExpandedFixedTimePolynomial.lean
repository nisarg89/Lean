import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedFixedResourcePolynomial
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedArraysFromSourceWordRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Allocation.HardnessExpandedTagEntryEmitterRAM
import Mathlib.Tactic

/-!
# Polynomial source time for the copied-market instance reducers

The rational source-table parser scans at most `n²` entries and each
scan is linear in the actual source word. The physical copied table
has `A² Q` entries, where `A` and `Q` have fixed-gap polynomial
witnesses. These two explicit parts give one natural-coefficient
polynomial bound for both compiled reductions.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open Polynomial
open ExpandedArraysFromSourceWordRAM

/-- A coarse cubic bound on the exact finite source-reader cost. -/
theorem sourceTagCost_le_cubic
    {n : ℕ} (u : Fin n → Fin n → ℚ) :
    let L := (FairDivision.FE.rationalInstanceBits u).length
    sourceTagCost u ≤ 10000 * (L + 1) ^ 3 := by
  dsimp
  let L := (FairDivision.FE.rationalInstanceBits u).length
  let H := (FairDivision.FE.rationalTableBits u).length
  have hparts := squareSource_components_le_length u
  change n ≤ L ∧ H ≤ L at hparts
  have hns : n.size ≤ L :=
    (Nat.size_le.2 n.lt_two_pow_self).trans hparts.1
  have hLs : L.size ≤ L :=
    Nat.size_le.2 L.lt_two_pow_self
  have hn2 : n * n ≤ L * L :=
    Nat.mul_le_mul hparts.1 hparts.1
  have hHn2 : H * (n * n) ≤ L * (L * L) :=
    Nat.mul_le_mul hparts.2 hn2
  have hL3 : L * (L * L) ≤ (L + 1) ^ 3 := by
    nlinarith
  have hL2 : L * L ≤ (L + 1) ^ 3 := by
    nlinarith
  dsimp [sourceTagCost,
    FairDivision.FE.SpernerRawGridDimensionHeadersRAM.headerCost]
  nlinarith

/-- One literal time polynomial at a fixed rational gap. -/
noncomputable def expandedFixedReductionTimePolynomial
    (ζ : ℚ) : Polynomial ℕ :=
  let A := expandedFixedAgentPolynomial ζ
  let Q := expandedFixedReplicationPolynomial ζ
  let e := ExpandedTagEntryEmitterRAM.entryRuler
    (expandedRationalInterpolation ζ)
  C 10000 * (X + 1) ^ 3 +
    C (1000 * (e + 1)) * (A + 1) ^ 2 * (Q + 1)

/-- The exact IMP+ source time for either copied-market output is
bounded by the literal polynomial at the actual source-word length. -/
theorem fixedReductionCost_polynomial
    {n : ℕ} (ζ : ℚ)
    (u : Fin n → Fin n → ℚ) :
    let L := (FairDivision.FE.rationalInstanceBits u).length
    let A := expandedFixedAgentCount ζ n
    let Q := expandedFixedReplicationCount ζ n
    let M := A * Q
    let N := A * M
    let e := ExpandedTagEntryEmitterRAM.entryRuler
      (expandedRationalInterpolation ζ)
    sourceTagCost u + 64 + 172 * N + 62 +
      (40 * A.size + 40 * M.size + 54 +
        (56 + 23 * e) * N) + 1 ≤
      (expandedFixedReductionTimePolynomial ζ).eval L := by
  dsimp
  let L := (FairDivision.FE.rationalInstanceBits u).length
  let A := expandedFixedAgentCount ζ n
  let Q := expandedFixedReplicationCount ζ n
  let M := A * Q
  let N := A * M
  let e := ExpandedTagEntryEmitterRAM.entryRuler
    (expandedRationalInterpolation ζ)
  let F := (A + 1) ^ 2 * (Q + 1)
  have hparts := squareSource_components_le_length u
  change n ≤ L ∧
    (FairDivision.FE.rationalTableBits u).length ≤ L
      at hparts
  have hApoly := Lax218471Proofs.PolynomialBounds.eval_mono
    (expandedFixedAgentPolynomial ζ) hparts.1
  have hQpoly := Lax218471Proofs.PolynomialBounds.eval_mono
    (expandedFixedReplicationPolynomial ζ) hparts.1
  rw [expandedFixedAgentPolynomial_eval] at hApoly
  rw [expandedFixedReplicationPolynomial_eval] at hQpoly
  have hA : A ≤
      (expandedFixedAgentPolynomial ζ).eval L := hApoly
  have hQ : Q ≤
      (expandedFixedReplicationPolynomial ζ).eval L := hQpoly
  have hAs : A.size ≤ A :=
    Nat.size_le.2 A.lt_two_pow_self
  have hMs : M.size ≤ M :=
    Nat.size_le.2 M.lt_two_pow_self
  have hA2 : A * A ≤ (A + 1) * (A + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hA_F : A ≤ F := by
    dsimp [F]
    have hAplus : A ≤ (A + 1) ^ 2 := by
      nlinarith
    exact hAplus.trans
      (Nat.le_mul_of_pos_right ((A + 1) ^ 2)
        (by omega : 0 < Q + 1))
  have hM_F : M ≤ F := by
    dsimp [M, F]
    have hAA : A ≤ (A + 1) ^ 2 := by
      nlinarith
    exact Nat.mul_le_mul hAA (by omega)
  have hN_F : N ≤ F := by
    dsimp [N, M, F]
    calc
      A * (A * Q) = (A * A) * Q := by ring
      _ ≤ (A + 1) ^ 2 * (Q + 1) :=
        Nat.mul_le_mul
          (by simpa [pow_two] using hA2)
          (by omega)
  have hF_mono : F ≤
      ((expandedFixedAgentPolynomial ζ).eval L + 1) ^ 2 *
      ((expandedFixedReplicationPolynomial ζ).eval L + 1) := by
    dsimp [F]
    exact Nat.mul_le_mul
      (Nat.pow_le_pow_left (by omega) 2)
      (by omega)
  have hsource := sourceTagCost_le_cubic u
  have hcoeff :
      (489 + 23 * e) * F ≤
        (1000 * (e + 1)) * F := by
    apply Nat.mul_le_mul_right
    omega
  have heval :
      (expandedFixedReductionTimePolynomial ζ).eval L =
      10000 * (L + 1) ^ 3 +
        1000 * (e + 1) *
          ((expandedFixedAgentPolynomial ζ).eval L + 1) ^ 2 *
          ((expandedFixedReplicationPolynomial ζ).eval L + 1) := by
    simp [expandedFixedReductionTimePolynomial, e]
  rw [heval]
  have hFpos : 1 ≤ F := by
    change 0 < (A + 1)^2*(Q+1)
    positivity
  have hscale :
      (1000 * (e + 1)) * F ≤
        1000 * (e + 1) *
          ((expandedFixedAgentPolynomial ζ).eval L + 1) ^ 2 *
          ((expandedFixedReplicationPolynomial ζ).eval L + 1) := by
    calc
      (1000 * (e + 1)) * F ≤
          (1000 * (e + 1)) *
            (((expandedFixedAgentPolynomial ζ).eval L + 1) ^ 2 *
              ((expandedFixedReplicationPolynomial ζ).eval L + 1)) :=
        Nat.mul_le_mul_left _ hF_mono
      _ = _ := by ring
  have hweighted :
      (228 + 23 * e) * N ≤
        (228 + 23 * e) * F :=
    Nat.mul_le_mul_left _ hN_F
  change sourceTagCost u + 64 + 172*N + 62 +
      (40*A.size + 40*M.size + 54 + (56+23*e)*N) + 1 ≤ _
  change sourceTagCost u ≤ 10000 * (L+1)^3 at hsource
  have hsizeA := hAs.trans hA_F
  have hsizeM := hMs.trans hM_F
  calc
    _ ≤ 10000*(L+1)^3 + (489+23*e)*F := by nlinarith only [hsource,hweighted,hsizeA,hsizeM,hFpos]
    _ ≤ _ := Nat.add_le_add_left (hcoeff.trans hscale) _

end FairDivision.FE.Hardness
