import FairDivision.Markets.HyllandZeckhauser.DimensionedAnswer.HardnessHZDimensionGraphLengthAcceptedInitial
import FairDivision.Markets.HyllandZeckhauser.DimensionedAnswer.HardnessHZDimensionGraphLengthRejectShortRAM
import Mathlib.Tactic

/-!
# Short initial run for a degree-invalid accepted source graph

A source word can pass the syntactic graph producer yet induce a graph
outside the threshold degree promise. The graph guard then returns the
empty threshold word before market work. Its concrete initial run has a
quadratic graph-scan cost, so polynomial time does not depend on a
market-size assertion for inadmissible graphs.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZDimensionGraphLengthAllWordInitial

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open CircuitTotalGraphRAMExecution
open HZGraphLengthAnswerFrame
open HZGraphLengthGuardRAM
open HZDimensionGraphLengthDecoderRAM
open HZDimensionGraphLengthAllWordSelector
open HZAllBooleanSourceAnswerRAM
open HZGuardedGraphWorkspaceSelector
open HZGraphWordPreprocessorRAM
open GraphWordAdmissibilityGuardRAM
open HZGuardedGraphBackendRAM ThresholdMarketScale MarketTotalWorkspaceSelector

variable (s : ThresholdMarketScale)

/-- The rejected graph run starts from the public input-selected guard
arrays and writes only the two carried source dimensions. -/
theorem allWordDimensionAnswer_accepted_reject_initial
    (source bits : List Bool)
    {n gates : ℕ} (C : PureCircuit n gates)
    (hdecode : decodePureCircuitWord source =
      some (⟨n, gates, C⟩ : PackedPureCircuit))
    (hgraph : totalGraphOutputWords source =
      bitWords (thresholdGraphBits
        (thresholdGraphOfPureCircuit C)))
    (hbad : ¬ (thresholdGraphOfPureCircuit C).IsAdmissible) :
    let y := allWordDimensionGraphLengthPayload source bits
    let B := s.allWordDimensionAnswerBound source bits
    ∃ τ, Run B
        (dimensionGraphLengthGuardedDecoder s)
        (initEnv (s.sourceAnswerExt source)
          (y.length :: y)) τ
        (14 + readGraphWordAndCheckCost (n + gates * 4) + 5) ∧
      τ.out = [n, n + gates * 4] := by
  classical
  let G := thresholdGraphOfPureCircuit C
  let y := allWordDimensionGraphLengthPayload source bits
  let B := s.allWordDimensionAnswerBound source bits
  let σ := initEnv (s.sourceAnswerExt source)
    (y.length :: y)
  let L := (thresholdGraphBits G).length
  let A := bits.length
  have hnonempty : totalGraphOutputWords source ≠ [] := by
    rw [hgraph]
    exact List.ne_nil_of_length_pos
      (canonicalGraphWord_positive G)
  have hy : y = dimensionGraphLengthInputWords
      G bits n (n + gates * 4) := by
    simpa [y, dimensionGraphLengthInputWords] using
      allWordPayload_accepted source bits C hdecode hgraph
  have hsourceB : s.sourceAnswerWordBound source bits =
      s.totalGraphHZWordBound (thresholdGraphBits G) bits := by
    simp [sourceAnswerWordBound, hnonempty, hdecode, G]
  have hBbase :
      s.totalGraphHZWordBound
        (thresholdGraphBits G) bits ≤ B := by
    rw [← hsourceB]
    dsimp [B, allWordDimensionAnswerBound]
    omega
  have hB : 3 < B := by
    dsimp [B, allWordDimensionAnswerBound]
    omega
  have hd₀ : n < B := by
    dsimp [B, allWordDimensionAnswerBound]
    simp [selectedDimensions, hnonempty, hdecode]
    omega
  have hd₁ : n + gates * 4 < B := by
    dsimp [B, allWordDimensionAnswerBound]
    simp [selectedDimensions, hnonempty, hdecode]
    omega
  have hinput : σ.InpBounded B :=
    s.allWordDimensionAnswerInput_bounded source bits
  have hL : n + gates * 4 ≤ L := by
    simpa [L] using thresholdGraphBits_vertex_le_length G
  have hRejected :
      s.totalGraphHZWordBound
        (thresholdGraphBits G) bits =
        10 * (L + A + 2) ^ 2 + 11 := by
    rw [s.totalGraphHZWordBound_on_rejected G hbad bits]
    rfl
  let k := L + A + 2
  have hK : 1 ≤ k := by dsimp [k]; omega
  have hLinear : k ≤ k ^ 2 := by
    simpa only [pow_two, Nat.mul_one] using Nat.mul_le_mul_left k hK
  have hVertices : n + gates * 4 + 1 ≤ k := by dsimp [k]; omega
  have hSquare : (n + gates * 4) * (n + gates * 4) ≤ k ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul
      (show n + gates * 4 ≤ k by omega) (show n + gates * 4 ≤ k by omega)
  rw [hRejected] at hBbase
  change 10 * k ^ 2 + 11 ≤ B at hBbase
  have hbinary :
      2 ^ (Nat.size (n + gates * 4) + 1) < B := by
    have hOld := two_pow_natSize_succ_le_linear
      (n + gates * 4)
    omega
  have hGraph :
      (n + gates * 4) * (n + gates * 4) +
        (n + gates * 4) + 1 < B := by
    omega
  have hExt : s.sourceAnswerExt source =
      graphGuardExt (n + gates * 4) := by
    funext a
    simp [sourceAnswerExt, hnonempty,
      hdecode, G, hbad]
  have hGuard : GuardWorkspace G σ := by
    unfold GuardWorkspace
    simp [σ, initEnv, hExt, graphGuardExt]
  obtain ⟨τ, hr, hout⟩ :=
    dimensionGraphLength_positive_reject_run
      s G bits hbad n (n + gates * 4) B
      hB hd₀ hd₁ hbinary hGraph σ
      (by simpa [σ, y, hy] using
        (show σ.inp = y.length :: y by rfl))
      hinput hGuard
  refine ⟨τ, ?_, ?_⟩
  · simpa [σ, y, hy] using hr
  · simpa [σ, initEnv] using hout

end HZDimensionGraphLengthAllWordInitial
end FairDivision.FE.Hardness
