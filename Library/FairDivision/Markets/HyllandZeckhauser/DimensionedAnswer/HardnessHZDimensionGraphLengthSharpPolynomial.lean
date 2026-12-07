import FairDivision.Markets.HyllandZeckhauser.DimensionedAnswer.HardnessHZDimensionGraphLengthSharpAllWordInitial
import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZAllBooleanSourcePolynomial
import Lax759944Proofs.Encoding
import Mathlib.Tactic

/-!
# Polynomial resources for the branch-exact all-word decoder

The two carried dimensions are physical input cells, so their binary
width is charged to the encoded input. The graph-invalid branch uses
only the quadratic graph scan. The one fixed decoder therefore has a
single polynomial binary-width and source-time envelope on all Boolean
source and HZ answer words.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZDimensionGraphLengthAllWordInitial

open LiteralBitEmitterRAM
open Lax759944.BinaryWordEncoding
open Lax759944Proofs.Encoding
open CircuitTotalGraphRAMExecution
open HZGraphLengthAnswerFrame
open HZDimensionGraphLengthAllWordSelector
open HZAllBooleanSourceAnswerRAM
open HZGuardedGraphWorkspaceSelector
open HZGraphWordPreprocessorRAM
open HZGuardedGraphBackendRAM GraphWordAdmissibilityGuardRAM
open Lax109476Proofs.RationalSizeBounds

variable (s : ThresholdMarketScale)

/-- Every input cell has binary width bounded by the binary length of
the whole numeric tape, with one extra bit for its natural-size
convention. -/
private theorem size_of_input_cell
    (y : List ℕ) (u : ℕ) (hu : u ∈ y) :
    Nat.size u ≤ bitSize y + 1 := by
  apply Nat.size_le.2
  exact mem_lt_two_pow_bitSize_add_one hu

/-- Adding two source dimensions to the existing graph-answer word
bound costs at most a quadratic binary-width allowance. -/
theorem sharpDimensionAnswerBound_width_polynomial
    (source bits : List Bool) :
    let y := allWordDimensionGraphLengthPayload source bits
    Nat.size (s.allWordDimensionAnswerBound source bits) ≤
      (graphHZResourceCoefficient s + 1200) *
        (bitSize y + 1) ^ 2 := by
  let x := graphLengthAnswerPayload source bits
  let y := allWordDimensionGraphLengthPayload source bits
  let d := selectedDimensions source
  let P := bitSize y
  let B₀ := s.sourceAnswerWordBound source bits + 2
  have hy : y = d.1 :: d.2 :: x := rfl
  have hlen : y.length ≤ P :=
    Lax759944Proofs.Encoding.length_le_bitSize y
  have hx : x.length ≤ y.length := by
    rw [hy]
    simp only [List.length_cons]
    omega
  have hbase := allSourceAnswerWordBound_width_polynomial s source bits
  have hbaseP : Nat.size B₀ ≤
      (graphHZResourceCoefficient s + 1010) *
        (P + 1) ^ 2 := by
    have hmono : (x.length + 1) ^ 2 ≤ (P + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have hcoef : 0 ≤ graphHZResourceCoefficient s + 1010 :=
      Nat.zero_le _
    have hm := Nat.mul_le_mul_left
      (graphHZResourceCoefficient s + 1010) hmono
    dsimp [B₀] at *
    exact hbase.trans hm
  have hd₀ : Nat.size d.1 ≤ P + 1 := by
    apply size_of_input_cell
    rw [hy]
    simp
  have hd₁ : Nat.size d.2 ≤ P + 1 := by
    apply size_of_input_cell
    rw [hy]
    simp
  have hlenSize : Nat.size y.length ≤ P :=
    (Lax109476Proofs.RationalSizeBounds.size_le_self
      y.length).trans hlen
  have htwenty : Nat.size 20 = 5 := by decide
  have hsum₁ := size_add_le B₀ d.1
  have hsum₂ := size_add_le (B₀ + d.1) d.2
  have hsum₃ := size_add_le (B₀ + d.1 + d.2) y.length
  have hsum₄ := size_add_le
    (B₀ + d.1 + d.2 + y.length) 20
  have hsize : Nat.size
      (B₀ + d.1 + d.2 + y.length + 20) ≤
        Nat.size B₀ + Nat.size d.1 +
          Nat.size d.2 + Nat.size y.length + 9 := by
    omega
  let q := (P + 1) ^ 2
  have hq : 1 ≤ q := Nat.pow_pos (Nat.zero_lt_succ _)
  have hbaseLe : 1 ≤ P + 1 := by omega
  have hquad : P + 1 ≤ q := by
    simpa only [q, pow_two, Nat.mul_one] using Nat.mul_le_mul_left (P + 1) hbaseLe
  have hconst : 9 ≤ 9 * q := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left 9 hq
  change Nat.size (B₀ + d.1 + d.2 + y.length + 20) ≤
    (graphHZResourceCoefficient s + 1200) * q
  calc
    _ ≤ Nat.size B₀ + 190 * q := by omega
    _ ≤ (graphHZResourceCoefficient s + 1010) * q + 190 * q :=
      Nat.add_le_add_right hbaseP _
    _ = _ := by ring

/-- The branch-exact decoder time is cubic in its physical numeric
input length, including the two dimensions and graph delimiter. -/
theorem sharpDimensionAnswerTime_polynomial
    (source bits : List Bool) :
    let y := allWordDimensionGraphLengthPayload source bits
    s.sharpDimensionAnswerTime source bits ≤
      (graphHZResourceCoefficient s + 1200) *
        (y.length + 1) ^ 3 := by
  classical
  rcases totalGraphOutputWords_cases source with
    hempty | ⟨n, gates, C, hdecode, hgraph⟩
  · simp only [sharpDimensionAnswerTime, hempty, ↓reduceIte]
    let q := ((allWordDimensionGraphLengthPayload source bits).length + 1) ^ 3
    have hq : 1 ≤ q := Nat.pow_pos (Nat.zero_lt_succ _)
    change 15 ≤ (graphHZResourceCoefficient s + 1200) * q
    calc
      15 ≤ (graphHZResourceCoefficient s + 1200) * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ hq
  · let G := thresholdGraphOfPureCircuit C
    let payload := graphHZPhysicalPayload G bits
    have hnonempty : totalGraphOutputWords source ≠ [] := by
      rw [hgraph]
      exact List.ne_nil_of_length_pos
        (HZGraphLengthGuardRAM.canonicalGraphWord_positive G)
    have hy := allWordPayload_accepted
      source bits C hdecode hgraph
    have hlen : payload.length + 1 ≤
        (allWordDimensionGraphLengthPayload source bits).length + 1 := by
      rw [hy]
      simp only [payload, G, List.length_cons]
      omega
    have hbase := s.guardedPhysicalGraphHZTime_polynomial G bits
    have hpow : (payload.length + 1) ^ 3 ≤
        ((allWordDimensionGraphLengthPayload
          source bits).length + 1) ^ 3 :=
      Nat.pow_le_pow_left hlen 3
    have hmul := Nat.mul_le_mul_left
      (graphHZResourceCoefficient s + 1000) hpow
    have htime : s.sharpDimensionAnswerTime source bits =
        11 + s.guardedPhysicalGraphHZTime G bits := by
      by_cases hG : G.IsAdmissible
      · simp [sharpDimensionAnswerTime, hnonempty,
          hdecode, hG, guardedPhysicalGraphHZTime, G]
        omega
      · simp [sharpDimensionAnswerTime, hnonempty,
          hdecode, hG, guardedPhysicalGraphHZTime, G]
        omega
    rw [htime]
    let q := ((allWordDimensionGraphLengthPayload source bits).length + 1) ^ 3
    have hq : 1 ≤ q := Nat.pow_pos (Nat.zero_lt_succ _)
    have hconstant : 11 ≤ 200 * q := by
      calc
        11 ≤ 200 * 1 := by decide
        _ ≤ 200 * q := Nat.mul_le_mul_left _ hq
    change 11 + s.guardedPhysicalGraphHZTime G bits ≤
      (graphHZResourceCoefficient s + 1200) * q
    calc
      _ ≤ 11 + (graphHZResourceCoefficient s + 1000) * (payload.length + 1) ^ 3 :=
        Nat.add_le_add_left hbase _
      _ ≤ 11 + (graphHZResourceCoefficient s + 1000) * q :=
        Nat.add_le_add_left hmul _
      _ ≤ 200 * q + (graphHZResourceCoefficient s + 1000) * q :=
        Nat.add_le_add_right hconstant _
      _ = _ := by ring

/-- The same source time is cubic in the finite TM's binary input size. -/
theorem sharpDimensionAnswerTime_bitSize_polynomial
    (source bits : List Bool) :
    let y := allWordDimensionGraphLengthPayload source bits
    s.sharpDimensionAnswerTime source bits ≤
      (graphHZResourceCoefficient s + 1200) *
        (bitSize y + 1) ^ 3 := by
  let y := allWordDimensionGraphLengthPayload source bits
  have hlen : y.length ≤ bitSize y :=
    Lax759944Proofs.Encoding.length_le_bitSize y
  have hpow : (y.length + 1) ^ 3 ≤
      (bitSize y + 1) ^ 3 :=
    Nat.pow_le_pow_left (by omega) 3
  exact (sharpDimensionAnswerTime_polynomial s source bits).trans
    (Nat.mul_le_mul_left _ hpow)

end HZDimensionGraphLengthAllWordInitial

namespace ThresholdMarketScale
export HZDimensionGraphLengthAllWordInitial
  (sharpDimensionAnswerBound_width_polynomial sharpDimensionAnswerTime_polynomial
    sharpDimensionAnswerTime_bitSize_polynomial)
end ThresholdMarketScale

end FairDivision.FE.Hardness
