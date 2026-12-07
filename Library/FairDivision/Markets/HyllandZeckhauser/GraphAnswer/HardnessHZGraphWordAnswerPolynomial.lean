import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZGraphWordAnswerRAMExecution
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketPolynomialWordBound
import FairDivision.Markets.HyllandZeckhauser.Encoding.Trace.HardnessHZAnswerPolynomialBound
import Lax759944Proofs.Encoding
import Lax109476Proofs.RationalSizeBounds
import Mathlib.Tactic

/-!
# Polynomial resources for the graph-word HZ answer stage

The public graph header is dense, so its vertex count is at most its input
length. At the fixed market scale, market size is linear in that count.
The rational decoder's word requirement is large in value but linear in
binary width. These bounds give one explicit polynomial word and time
budget for lowering the fixed answer RAM to a TM2.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZGraphWordPreprocessorRAM

open ThresholdMarketScale
open MarketLocalCountExpr
open LiteralBitEmitterRAM Lax109476Proofs.RationalSizeBounds
open Lax759944Proofs.Encoding

/-- A smaller quadratic coefficient for the graph and market header
word bound alone. -/
def graphHZMarketCoefficient
    (s : ThresholdMarketScale) : ℕ :=
  100 + uniformCountBound s +
    s.perVertexBuyerBound +
    s.perVertexBuyerBound ^ 2 +
    2 * s.wireMultiplicity

/-- A constant at each fixed market scale. It absorbs the graph-table
expression sizes, fixed rational components, and market population bound. -/
def graphHZResourceCoefficient
    (s : ThresholdMarketScale) : ℕ :=
  100000 +
    1000 * uniformCountBound s +
    1000 * s.perVertexBuyerBound +
    1000 * s.perVertexBuyerBound ^ 2 +
    1000 * s.wireMultiplicity +
    1000 * ((buyerCountExpr s).size +
      (goodCountExpr s).size) +
    1000 * Nat.size s.decoderEndpointHeight +
    1000 * Nat.size (2 * s.k) +
    1000 * Nat.size s.lowerEndpoint.num.natAbs +
    1000 * Nat.size s.lowerEndpoint.den +
    1000 * Nat.size (2 * (s.k : ℚ)).num.natAbs +
    1000 * Nat.size (2 * (s.k : ℚ)).den

/-- The source vertex count and HZ answer-bit count are directly
bounded by the numeric graph-plus-answer tape length. -/
theorem graphHZInput_dimensions
    {n : ℕ} (G : ThresholdGraph n)
    (bits : List Bool) :
    n ≤ (graphHZPhysicalPayload G bits).length ∧
    bits.length ≤
      (graphHZPhysicalPayload G bits).length := by
  have hn := thresholdGraphBits_vertex_le_length G
  dsimp [graphHZPhysicalPayload]
  simp [bitWords] at *
  omega

/-- The market-writer part of the combined word bound is quadratic
in the public graph-plus-answer input length at any fixed scale. -/
theorem marketWriterWordBound_le_graphInputQuadratic
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (bits : List Bool) :
    let P := (graphHZPhysicalPayload G bits).length
    s.marketWriterWordBound G ≤
      graphHZMarketCoefficient s * (P + 1) ^ 2 := by
  let P := (graphHZPhysicalPayload G bits).length
  let d := s.perVertexBuyerBound
  let e := uniformCountBound s
  let w := s.wireMultiplicity
  have hn : n ≤ P :=
    (graphHZInput_dimensions G bits).1
  have hbase := s.marketWriterWordBound_le_polynomial G hG
  have hn2 : n * n ≤ P * P :=
    Nat.mul_le_mul hn hn
  have hnd : n * d ≤ P * d :=
    Nat.mul_le_mul_right d hn
  have hnd2 : (n * d) * (n * d) ≤
      (P * d) * (P * d) :=
    Nat.mul_le_mul hnd hnd
  have hQ : P * P ≤ (P + 1) ^ 2 := by
    nlinarith
  dsimp [graphHZMarketCoefficient]
  nlinarith

/-- The binary width of the combined finite word bound is polynomial
in the numeric input length. The coefficient is independent of G and
of the HZ answer. -/
theorem graphHZAnswerWordBound_width_polynomial
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (bits : List Bool) :
    Nat.size (graphHZAnswerWordBound s G hG bits) ≤
      graphHZResourceCoefficient s *
        ((graphHZPhysicalPayload G bits).length + 1) ^ 2 := by
  let X := graphHZPhysicalPayload G bits
  let P := X.length
  let A := s.marketSize G
  let M := s.marketWriterWordBound G
  let H := s.hzAnswerWordBound G bits
  let C := graphHZResourceCoefficient s
  have hDims := graphHZInput_dimensions G bits
  have hn : n ≤ P := hDims.1
  have hbits : bits.length ≤ P := hDims.2
  have hA : A ≤ P * s.perVertexBuyerBound :=
    (s.marketSize_le_linear G hG).trans
      (Nat.mul_le_mul_right _ hn)
  have hM : M ≤
      graphHZMarketCoefficient s * (P + 1) ^ 2 := by
    simpa [M, P, X] using
      marketWriterWordBound_le_graphInputQuadratic s G hG bits
  have hMsize : Nat.size M ≤ M :=
    Lax109476Proofs.RationalSizeBounds.size_le_self M
  have hHsize := s.hzAnswerWordBound_size_le G bits
  have hHeight := s.hzAnswerMachineHeight_size_le bits
  have hAsize : Nat.size A ≤ A :=
    Lax109476Proofs.RationalSizeBounds.size_le_self A
  have hnsize : Nat.size n ≤ n :=
    Lax109476Proofs.RationalSizeBounds.size_le_self n
  have hXsize : Nat.size P ≤ P :=
    Lax109476Proofs.RationalSizeBounds.size_le_self P
  have hsum₁ := size_add_le M H
  have hsum₂ := size_add_le (M + H) P
  have hsum₃ := size_add_le (M + H + P) 10
  have hten : Nat.size 10 = 4 := by decide
  have hsum :
      Nat.size (M + H + P + 10) ≤
        Nat.size M + Nat.size H + Nat.size P + 7 := by
    omega
  have hQ : P + 1 ≤ (P + 1) ^ 2 := by
    nlinarith
  let d := s.perVertexBuyerBound
  let e := Nat.size s.decoderEndpointHeight
  let k := Nat.size (2 * s.k)
  let r := Nat.size s.lowerEndpoint.num.natAbs + Nat.size s.lowerEndpoint.den +
    Nat.size (2 * (s.k : ℚ)).num.natAbs + Nat.size (2 * (s.k : ℚ)).den
  let T := 100 * (d + e + k + r + 1) + 1000
  change A ≤ P * d at hA
  change (s.hzAnswerMachineHeight bits).size ≤ bits.length + 2 + e + k at hHeight
  have hHeight' : (s.hzAnswerMachineHeight bits).size ≤ P + 2 + e + k := by omega
  have hLinear : Nat.size H + Nat.size P + 7 ≤ (19 + d) * P + 103 + 16 * e + 16 * k + r := by
    change Nat.size H ≤ bits.length + 64 + 16 * (s.hzAnswerMachineHeight bits).size +
      A.size + n.size + Nat.size s.lowerEndpoint.num.natAbs + Nat.size s.lowerEndpoint.den +
      Nat.size (2 * (s.k : ℚ)).num.natAbs + Nat.size (2 * (s.k : ℚ)).den at hHsize
    have hFixed : r = Nat.size s.lowerEndpoint.num.natAbs + Nat.size s.lowerEndpoint.den +
      Nat.size (2 * (s.k : ℚ)).num.natAbs + Nat.size (2 * (s.k : ℚ)).den := rfl
    nlinarith only [hHsize, hFixed, hbits, hHeight', hAsize, hA, hnsize, hn, hXsize]
  have hTlinear : (19 + d) * P + 103 + 16 * e + 16 * k + r ≤ T * (P + 1) := by
    change _ ≤ (100 * (d + e + k + r + 1) + 1000) * (P + 1)
    nlinarith only [Nat.zero_le (P * d), Nat.zero_le (P * e), Nat.zero_le (P * k),
      Nat.zero_le (P * r), Nat.zero_le P, Nat.zero_le d, Nat.zero_le e, Nat.zero_le k, Nat.zero_le r]
  have hResidual : Nat.size H + Nat.size P + 7 ≤ T * (P + 1) ^ 2 :=
    hLinear.trans (hTlinear.trans (Nat.mul_le_mul_left T hQ))
  have hCoef : graphHZMarketCoefficient s + T ≤ C := by
    dsimp [C, T, d, e, k, r, graphHZResourceCoefficient, graphHZMarketCoefficient]
    omega
  change Nat.size (M + H + P + 10) ≤ C * (P + 1) ^ 2
  calc
    Nat.size (M + H + P + 10) ≤ Nat.size M + (Nat.size H + Nat.size P + 7) := by omega
    _ ≤ graphHZMarketCoefficient s * (P + 1) ^ 2 + T * (P + 1) ^ 2 :=
      Nat.add_le_add (hMsize.trans hM) hResidual
    _ = (graphHZMarketCoefficient s + T) * (P + 1) ^ 2 := (Nat.add_mul _ _ _).symm
    _ ≤ C * (P + 1) ^ 2 := Nat.mul_le_mul_right _ hCoef

/-- The fixed graph-table preparation cost is quadratic in vertices,
with a coefficient depending only on the release scale. -/
theorem graphMarketTablesCost_le_quadratic
    (s : ThresholdMarketScale) (n : ℕ) :
    graphMarketTablesCost s n ≤
      (5000 + 100 * ((buyerCountExpr s).size +
        (goodCountExpr s).size)) * (n + 1) ^ 2 := by
  dsimp [graphMarketTablesCost]
  nlinarith

/-- The complete fixed source-language decoder has a polynomial cost
in its graph-plus-answer numeric tape length. -/
theorem graphHZAnswerSourceCost_polynomial
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (bits : List Bool) :
    let P := (graphHZPhysicalPayload G bits).length
    graphHZAnswerSourceCost s G bits ≤
      graphHZResourceCoefficient s * (P + 1) ^ 3 := by
  let P := (graphHZPhysicalPayload G bits).length
  let A := s.marketSize G
  let H := s.hzAnswerMachineHeight bits
  let d := s.perVertexBuyerBound
  let C := graphHZResourceCoefficient s
  have hDims := graphHZInput_dimensions G bits
  have hn : n ≤ P := hDims.1
  have hbits : bits.length ≤ P := hDims.2
  have hA : A ≤ P * d :=
    (s.marketSize_le_linear G hG).trans
      (Nat.mul_le_mul_right _ hn)
  have hAsquare : A * A ≤
      (P * d) * (P * d) :=
    Nat.mul_le_mul hA hA
  have hTable := graphMarketTablesCost_le_quadratic s n
  have hVertex := s.vertexInstructionBudget_size_bound H
  have hHeight := s.hzAnswerMachineHeight_size_le bits
  have hVertexMul := Nat.mul_le_mul_right n hVertex
  have hHeightMul := Nat.mul_le_mul_right n hHeight
  have hn2 : n * n ≤ P * P :=
    Nat.mul_le_mul hn hn
  have hQ : (n + 1) ^ 2 ≤ (P + 1) ^ 2 := by
    have hm := Nat.mul_le_mul
      (show n + 1 ≤ P + 1 by omega)
      (show n + 1 ≤ P + 1 by omega)
    simpa only [pow_two] using hm
  have hQ2 : (P + 1) ^ 2 ≤ (P + 1) ^ 3 := by
    nlinarith
  have hTableMono := Nat.mul_le_mul_left
    (5000 + 100 * ((buyerCountExpr s).size +
      (goodCountExpr s).size)) hQ
  let Q := (P + 1) ^ 3
  let e := Nat.size s.decoderEndpointHeight
  let k := Nat.size (2 * s.k)
  let g := (buyerCountExpr s).size + (goodCountExpr s).size
  have hP2Q : P * P ≤ Q := by
    change P * P ≤ (P + 1) ^ 3
    exact (Nat.mul_le_mul (Nat.le_succ P) (Nat.le_succ P)).trans
      (by simpa only [pow_two] using hQ2)
  have hPQ : P ≤ Q := by
    change P ≤ (P + 1) ^ 3
    exact (Nat.le_succ P).trans (by
      simpa only [pow_one] using
        Nat.pow_le_pow_right (by omega : 0 < P + 1) (by decide : 1 ≤ 3))
  have hOneQ : 1 ≤ Q := by
    change 0 < (P + 1) ^ 3
    exact Nat.pow_pos (Nat.succ_pos P)
  have hnQ : n ≤ Q := hn.trans hPQ
  have hn2Q : n * n ≤ Q := hn2.trans hP2Q
  have hbitsQ : bits.length ≤ Q := hbits.trans hPQ
  have hsizeNQ : n.size ≤ Q := (Lax109476Proofs.RationalSizeBounds.size_le_self n).trans hnQ
  have hAQ : A ≤ d * Q := hA.trans (by simpa only [Nat.mul_comm] using Nat.mul_le_mul_right d hPQ)
  have hA2Q : A * A ≤ d ^ 2 * Q := by
    calc
      A * A ≤ (P * d) * (P * d) := hAsquare
      _ = d ^ 2 * (P * P) := by ring
      _ ≤ d ^ 2 * Q := Nat.mul_le_mul_left _ hP2Q
  have hTableQ : graphMarketTablesCost s n ≤ (5000 + 100 * g) * Q :=
    hTable.trans (hTableMono.trans (Nat.mul_le_mul_left _ hQ2))
  have hHeightN : H.size * n ≤ (e + k + 3) * Q := by
    have hHeightP : H.size ≤ P + 2 + e + k := by
      change H.size ≤ bits.length + 2 + e + k at hHeight
      omega
    calc
      H.size * n ≤ (P + 2 + e + k) * n := Nat.mul_le_mul_right n hHeightP
      _ ≤ (P + 2 + e + k) * P := Nat.mul_le_mul_left _ hn
      _ = P * P + (2 + e + k) * P := by ring
      _ ≤ Q + (2 + e + k) * Q := Nat.add_le_add hP2Q (Nat.mul_le_mul_left _ hPQ)
      _ = (e + k + 3) * Q := by ring
  have hVertexQ : (s.vertexInstructionBudget H + 4) * n ≤ (5204 + 400 * e + 400 * k) * Q := by
    calc
      (s.vertexInstructionBudget H + 4) * n ≤ (4000 + 400 * H.size + 4) * n :=
        Nat.mul_le_mul_right n (Nat.add_le_add_right hVertex 4)
      _ = 4004 * n + 400 * (H.size * n) := by ring
      _ ≤ 4004 * Q + 400 * ((e + k + 3) * Q) :=
        Nat.add_le_add (Nat.mul_le_mul_left 4004 hnQ) (Nat.mul_le_mul_left 400 hHeightN)
      _ = (5204 + 400 * e + 400 * k) * Q := by ring
  let c := 80000 + 511 * d + 500 * d ^ 2 + 100 * g + 400 * e + 400 * k
  have hCost : graphHZAnswerSourceCost s G bits ≤ c * Q := by
    unfold graphHZAnswerSourceCost
    change (3 + (((9 * (n.size + 1) + 8) + (25 * n.size + 22) + 2 + 4) +
      (12 * (n * n) + 6) + 2 + (graphMarketTablesCost s n + (12 * (n * n) + 10)) + 13)) +
      (((11 * A + 9) + (19 * n + 6) + 24) +
      (500 * bits.length + 500 * (A * A + A) + 100 +
      ((s.vertexInstructionBudget H + 4) * n + 6) + 20)) ≤ c * Q
    change _ ≤ (80000 + 511 * d + 500 * d ^ 2 + 100 * g + 400 * e + 400 * k) * Q
    nlinarith only [hsizeNQ, hnQ, hn2Q, hbitsQ, hAQ, hA2Q, hTableQ, hVertexQ, hOneQ]
  have hC : c ≤ C := by
    dsimp [c, C, d, e, k, g, graphHZResourceCoefficient]
    omega
  exact hCost.trans (Nat.mul_le_mul_right Q hC)

end HZGraphWordPreprocessorRAM
end FairDivision.FE.Hardness
