import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZAllBooleanSourceAnswerRAM
import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZGuardedWordWidthPolynomial
import Mathlib.Tactic

/-!
# Polynomial resources for the graph-length answer stage

All bounds use the length of the numeric input to this stage. This
covers every Boolean source and every proposed Boolean HZ answer,
including rejected source words and degree-invalid graph outputs.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZAllBooleanSourceAnswerRAM

open LiteralBitEmitterRAM
open HZGraphLengthAnswerFrame
open HZGraphLengthGuardRAM
open HZGuardedGraphWorkspaceSelector
open HZGraphWordPreprocessorRAM HZGuardedGraphBackendRAM
open CircuitTotalGraphRAMExecution

variable (s : ThresholdMarketScale)

private theorem size_add_two_le (B : ℕ) :
    Nat.size (B + 2) ≤ Nat.size B + 2 := by
  apply Nat.size_le.2
  have hB : B < 2 ^ Nat.size B := Nat.lt_size_self B
  have hpos : 0 < 2 ^ Nat.size B := Nat.two_pow_pos _
  rw [pow_add]
  norm_num
  omega

/-- Uniform quadratic bit-width of the enlarged numeric word bound. -/
theorem allSourceAnswerWordBound_width_polynomial
    (source bits : List Bool) :
    let x := graphLengthAnswerPayload source bits
    Nat.size (s.sourceAnswerWordBound source bits + 2) ≤
      (graphHZResourceCoefficient s + 1010) *
        (x.length + 1) ^ 2 := by
  classical
  rcases totalGraphOutputWords_cases source with
    hempty | ⟨n, gates, C, hdecode, hgraph⟩
  · have hx := graphLengthAnswerPayload_empty source bits hempty
    have hB : s.sourceAnswerWordBound source bits =
        emptyGraphAnswerWordBound bits := by
      simp [sourceAnswerWordBound, hempty]
    have hsize := size_add_two_le
      (emptyGraphAnswerWordBound bits)
    have hself : Nat.size (emptyGraphAnswerWordBound bits) ≤
        emptyGraphAnswerWordBound bits :=
      Lax109476Proofs.RationalSizeBounds.size_le_self _
    rw [hx, hB]
    simp only [List.length_cons]
    have hbits : (bitWords bits).length = bits.length := by simp [bitWords]
    rw [hbits]
    let q := (bits.length + 1 + 1 + 1) ^ 2
    have hmono : (bits.length + 2) ^ 2 ≤ q := Nat.pow_le_pow_left (by omega) 2
    have hq : 1 ≤ q := Nat.pow_pos (by omega)
    have hconstant : 13 ≤ 13 * q := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left 13 hq
    change _ ≤ (graphHZResourceCoefficient s + 1010) * q
    calc
      _ ≤ emptyGraphAnswerWordBound bits + 2 :=
        hsize.trans (Nat.add_le_add_right hself 2)
      _ ≤ 10 * q + 13 := by
        dsimp only [emptyGraphAnswerWordBound]
        omega
      _ ≤ 23 * q := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · let G := thresholdGraphOfPureCircuit C
    let payload := graphHZPhysicalPayload G bits
    have hnonempty : totalGraphOutputWords source ≠ [] := by
      rw [hgraph]
      exact List.ne_nil_of_length_pos (canonicalGraphWord_positive G)
    have hx : graphLengthAnswerPayload source bits =
        (bitWords (thresholdGraphBits G)).length :: payload := by
      simp [graphLengthAnswerPayload, hgraph,
        payload, graphHZPhysicalPayload, G]
    have hB : s.sourceAnswerWordBound source bits =
        s.totalGraphHZWordBound (thresholdGraphBits G) bits := by
      simp [sourceAnswerWordBound, hnonempty, hdecode, G]
    have hsize := size_add_two_le
      (s.totalGraphHZWordBound (thresholdGraphBits G) bits)
    have hbase :=
      s.totalGraphHZWordBound_width_polynomial G bits
    rw [hx, hB]
    simp only [List.length_cons]
    let q := (payload.length + 1 + 1) ^ 2
    have hmono : (payload.length + 1) ^ 2 ≤ q := Nat.pow_le_pow_left (by omega) 2
    have hq : 1 ≤ q := Nat.pow_pos (by omega)
    have hconstant : 2 ≤ 10 * q := by
      calc
        2 ≤ 10 * 1 := by decide
        _ ≤ 10 * q := Nat.mul_le_mul_left _ hq
    change _ ≤ (graphHZResourceCoefficient s + 1010) * q
    calc
      _ ≤ (graphHZResourceCoefficient s + 1000) * (payload.length + 1) ^ 2 + 2 :=
        hsize.trans (Nat.add_le_add_right hbase 2)
      _ ≤ (graphHZResourceCoefficient s + 1000) * q + 2 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ hmono) 2
      _ ≤ (graphHZResourceCoefficient s + 1000) * q + 10 * q :=
        Nat.add_le_add_left hconstant _
      _ = _ := by ring

/-- Uniform cubic source-step bound for the fixed graph-length command. -/
theorem allSourceAnswerTime_polynomial
    (source bits : List Bool) :
    let x := graphLengthAnswerPayload source bits
    s.sourceAnswerTime source bits ≤
      (graphHZResourceCoefficient s + 1010) *
        (x.length + 1) ^ 3 := by
  classical
  rcases totalGraphOutputWords_cases source with
    hempty | ⟨n, gates, C, hdecode, hgraph⟩
  · have hx := graphLengthAnswerPayload_empty source bits hempty
    have ht : s.sourceAnswerTime source bits = 9 := by
      simp [sourceAnswerTime, hempty]
    rw [hx, ht]
    simp only [List.length_cons]
    have hq : 1 ≤ ((bitWords bits).length + 1 + 1 + 1) ^ 3 := Nat.pow_pos (by omega)
    calc
      9 ≤ (graphHZResourceCoefficient s + 1010) * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ hq
  · let G := thresholdGraphOfPureCircuit C
    let payload := graphHZPhysicalPayload G bits
    have hnonempty : totalGraphOutputWords source ≠ [] := by
      rw [hgraph]
      exact List.ne_nil_of_length_pos (canonicalGraphWord_positive G)
    have hx : graphLengthAnswerPayload source bits =
        (bitWords (thresholdGraphBits G)).length :: payload := by
      simp [graphLengthAnswerPayload, hgraph,
        payload, graphHZPhysicalPayload, G]
    have ht : s.sourceAnswerTime source bits =
        5 + s.guardedPhysicalGraphHZTime G bits := by
      simp [sourceAnswerTime, hnonempty, hdecode, G]
    have hbase := s.guardedPhysicalGraphHZTime_polynomial G bits
    rw [hx, ht]
    simp only [List.length_cons]
    let q := (payload.length + 1 + 1) ^ 3
    have hmono : (payload.length + 1) ^ 3 ≤ q := Nat.pow_le_pow_left (by omega) 3
    have hq : 1 ≤ q := Nat.pow_pos (by omega)
    have hconstant : 5 ≤ 10 * q := by
      calc
        5 ≤ 10 * 1 := by decide
        _ ≤ 10 * q := Nat.mul_le_mul_left _ hq
    change _ ≤ (graphHZResourceCoefficient s + 1010) * q
    calc
      5 + s.guardedPhysicalGraphHZTime G bits ≤
          5 + (graphHZResourceCoefficient s + 1000) * (payload.length + 1) ^ 3 :=
        Nat.add_le_add_left hbase _
      _ ≤ 5 + (graphHZResourceCoefficient s + 1000) * q :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hmono) _
      _ ≤ 10 * q + (graphHZResourceCoefficient s + 1000) * q :=
        Nat.add_le_add_right hconstant _
      _ = _ := by ring

/-- The all-source output is either the empty default or a Boolean
threshold-answer word. -/
theorem sourceAnswerWords_empty_or_bits
    (source bits : List Bool) :
    s.sourceAnswerWords source bits = [] ∨
      ∃ outputBits : List Bool,
        s.sourceAnswerWords source bits = bitWords outputBits := by
  classical
  by_cases hEmpty : totalGraphOutputWords source = []
  · exact Or.inl (by simp [sourceAnswerWords, hEmpty])
  · cases hdecode : decodePureCircuitWord source with
    | none =>
        exact Or.inl (by simp [sourceAnswerWords, hEmpty, hdecode])
    | some packed =>
        rcases packed with ⟨n, gates, C⟩
        let G := thresholdGraphOfPureCircuit C
        by_cases hG : G.IsAdmissible
        · refine Or.inr ⟨offsetHZToThresholdAnswerWord s
            (thresholdGraphBits G, bits), ?_⟩
          simp [sourceAnswerWords, hEmpty, hdecode,
            guardedThresholdAnswerWords, G, hG]
        · exact Or.inl (by
            simp [sourceAnswerWords, hEmpty, hdecode,
              guardedThresholdAnswerWords, G, hG])

end HZAllBooleanSourceAnswerRAM
end FairDivision.FE.Hardness
