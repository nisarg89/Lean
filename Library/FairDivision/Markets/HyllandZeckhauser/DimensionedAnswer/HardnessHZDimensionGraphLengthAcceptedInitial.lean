import FairDivision.Markets.HyllandZeckhauser.DimensionedAnswer.HardnessHZDimensionGraphLengthAllWordInitial
import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZGraphWordAnswerInitialRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketPolynomialWordBound
import Mathlib.Tactic

/-!
# All-word positive graph output through the dimension decoder

For any source accepted by the total graph producer, its decoded
circuit gives the exact graph and dimension cells. The fixed decoder
then returns those dimensions plus either the threshold answer or the
empty threshold suffix, depending on the graph degree promise. The
unpromised degree-invalid case uses only graph-guard arrays.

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
open HZGuardedGraphBackendRAM
open MarketTotalWorkspaceSelector ThresholdMarketScale MarketLocalCountExpr

variable (s : ThresholdMarketScale)

/-- Concrete initial run for every positive graph output selected by
the all-Boolean source producer. -/
theorem allWordDimensionAnswer_accepted_initial
    (source bits : List Bool)
    {n gates : ℕ} (C : PureCircuit n gates)
    (hdecode : decodePureCircuitWord source =
      some (⟨n, gates, C⟩ : PackedPureCircuit))
    (hgraph : totalGraphOutputWords source =
      bitWords (thresholdGraphBits
        (thresholdGraphOfPureCircuit C))) :
    let G := thresholdGraphOfPureCircuit C
    let y := allWordDimensionGraphLengthPayload source bits
    let B := s.allWordDimensionAnswerBound source bits
    ∃ τ, Run B
        (dimensionGraphLengthGuardedDecoder s)
        (initEnv (s.sourceAnswerExt source)
          (y.length :: y)) τ
        (14 + readGraphWordAndCheckCost (n + gates * 4) +
          acceptedGraphHZBackendCost s G bits + 5) ∧
      τ.out = n :: (n + gates * 4) ::
        guardedThresholdAnswerWords s G bits := by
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
  have hbinary :
      2 ^ (Nat.size (n + gates * 4) + 1) < B := by
    by_cases hG : G.IsAdmissible
    · have hb := (graphHZAnswerWordBound_conditions
        s G hG bits).1
      have hold : graphHZAnswerWordBound s G hG bits ≤ B := by
        rw [← s.totalGraphHZWordBound_on_admissible G hG bits]
        exact hBbase
      exact hb.trans_le hold
    · have hL : n + gates * 4 ≤ L := by
        simpa [L] using thresholdGraphBits_vertex_le_length G
      have hOld := two_pow_natSize_succ_le_linear
        (n + gates * 4)
      have hRejected :
          s.totalGraphHZWordBound
            (thresholdGraphBits G) bits =
            10 * (L + A + 2) ^ 2 + 11 := by
        rw [s.totalGraphHZWordBound_on_rejected G hG bits]
        rfl
      let k := L + A + 2
      have hK : 1 ≤ k := by dsimp [k]; omega
      have hLinear : k ≤ k ^ 2 := by
        simpa only [pow_two, Nat.mul_one] using Nat.mul_le_mul_left k hK
      have hVertices : n + gates * 4 + 1 ≤ k := by dsimp [k]; omega
      rw [hRejected] at hBbase
      change 10 * k ^ 2 + 11 ≤ B at hBbase
      omega
  have hGraph :
      (n + gates * 4) * (n + gates * 4) +
        (n + gates * 4) + 1 < B := by
    by_cases hG : G.IsAdmissible
    · have hb := (graphHZAnswerWordBound_conditions
        s G hG bits).2.1
      have hOld : graphHZAnswerWordBound s G hG bits ≤ B := by
        rw [← s.totalGraphHZWordBound_on_admissible G hG bits]
        exact hBbase
      exact hb.trans_le hOld
    · have hL : n + gates * 4 ≤ L := by
        simpa [L] using thresholdGraphBits_vertex_le_length G
      have hRejected :
          s.totalGraphHZWordBound
            (thresholdGraphBits G) bits =
            10 * (L + A + 2) ^ 2 + 11 := by
        rw [s.totalGraphHZWordBound_on_rejected G hG bits]
        rfl
      let k := L + A + 2
      have hK : 1 ≤ k := by dsimp [k]; omega
      have hLinear : k ≤ k ^ 2 := by
        simpa only [pow_two, Nat.mul_one] using Nat.mul_le_mul_left k hK
      have hVertices : n + gates * 4 ≤ k := by dsimp [k]; omega
      have hSquare : (n + gates * 4) * (n + gates * 4) ≤ k ^ 2 := by
        simpa only [pow_two] using Nat.mul_le_mul hVertices hVertices
      rw [hRejected] at hBbase
      change 10 * k ^ 2 + 11 ≤ B at hBbase
      omega
  have hacceptedBounds : ∀ hG : G.IsAdmissible,
      uniformCountBound s ≤ B ∧
      s.marketSize G < B ∧
      s.marketSize G * s.marketSize G < B ∧
      2 ^ (bits.length + 1) < B ∧
      2 * (s.hzAnswerMachineHeight bits) ^ 2 + 3 < B ∧
      2 * (2 * (s.hzAnswerMachineHeight bits) *
        (s.hzAnswerMachineHeight bits)) ^ 2 + 3 < B ∧
      2 * (2 * (s.hzAnswerMachineHeight bits) *
        (s.hzAnswerMachineHeight bits) *
        (s.hzAnswerMachineHeight bits)) ^ 2 + 3 < B ∧
      s.lowerEndpoint.num.natAbs < B ∧
      s.lowerEndpoint.den < B ∧
      (2 * (s.k : ℚ)).num.natAbs < B ∧
      (2 * (s.k : ℚ)).den < B := by
    intro hG
    rcases graphHZAnswerWordBound_conditions
      s G hG bits with
      ⟨_, _, hu, hm, hmsq, hp,
        hb₀, hb₁, hb₂, hln, hld, hsn, hsd, _, _⟩
    have hOld : graphHZAnswerWordBound s G hG bits ≤ B := by
      rw [← s.totalGraphHZWordBound_on_admissible G hG bits]
      exact hBbase
    exact ⟨hu.trans hOld, hm.trans_le hOld,
      hmsq.trans_le hOld, hp.trans_le hOld,
      hb₀.trans_le hOld, hb₁.trans_le hOld,
      hb₂.trans_le hOld, hln.trans_le hOld,
      hld.trans_le hOld, hsn.trans_le hOld,
      hsd.trans_le hOld⟩
  have hGuard : GuardWorkspace G σ := by
    by_cases hG : G.IsAdmissible
    · have hExt : s.sourceAnswerExt source =
          graphHZAnswerExt s G := by
        funext a
        simp [sourceAnswerExt, hnonempty,
          hdecode, G, hG]
      rcases graphHZInitialWorkspace s G hG bits with
        ⟨hw, _, _, _, _⟩
      have hw' : s.GraphWordWorkspace G σ := by
        simpa only [σ, initEnv, hExt, GraphWordWorkspace, MarketScratchCapacities,
          MarketGlobalArrayLengths, FlatDescriptorLengths] using hw
      exact ⟨hw'.1, hw'.2.1,
        hw'.2.2.1, hw'.2.2.2.1,
        hw'.2.2.2.2.1, hw'.2.2.2.2.2.1⟩
    · have hExt : s.sourceAnswerExt source =
          graphGuardExt (n + gates * 4) := by
        funext a
        simp [sourceAnswerExt, hnonempty,
          hdecode, G, hG]
      unfold GuardWorkspace
      simp [σ, initEnv, hExt, graphGuardExt]
  have haccepted : ∀ hG : G.IsAdmissible,
      s.GraphWordWorkspace G σ ∧
      σ.arrs "hz.price.s" =
        List.replicate (s.marketSize G) 0 ∧
      σ.arrs "hz.price.n" =
        List.replicate (s.marketSize G) 0 ∧
      σ.arrs "hz.price.d" =
        List.replicate (s.marketSize G) 0 ∧
      (σ.arrs "hz.highBases").length = n + gates * 4 := by
    intro hG
    have hExt : s.sourceAnswerExt source =
        graphHZAnswerExt s G := by
      funext a
      simp [sourceAnswerExt, hnonempty,
        hdecode, G, hG]
    rcases graphHZInitialWorkspace s G hG bits with
      ⟨hw, hps, hpn, hpd, hbase⟩
    simpa only [σ, initEnv, hExt, GraphWordWorkspace, MarketScratchCapacities,
      MarketGlobalArrayLengths, FlatDescriptorLengths] using
      (show s.GraphWordWorkspace G
          (initEnv (graphHZAnswerExt s G)
            ((graphHZPhysicalPayload G bits).length ::
              graphHZPhysicalPayload G bits)) ∧
        (initEnv (graphHZAnswerExt s G)
          ((graphHZPhysicalPayload G bits).length ::
            graphHZPhysicalPayload G bits)).arrs "hz.price.s" =
            List.replicate (s.marketSize G) 0 ∧
        (initEnv (graphHZAnswerExt s G)
          ((graphHZPhysicalPayload G bits).length ::
            graphHZPhysicalPayload G bits)).arrs "hz.price.n" =
            List.replicate (s.marketSize G) 0 ∧
        (initEnv (graphHZAnswerExt s G)
          ((graphHZPhysicalPayload G bits).length ::
            graphHZPhysicalPayload G bits)).arrs "hz.price.d" =
            List.replicate (s.marketSize G) 0 ∧
        ((initEnv (graphHZAnswerExt s G)
          ((graphHZPhysicalPayload G bits).length ::
            graphHZPhysicalPayload G bits)).arrs
            "hz.highBases").length = n + gates * 4
        from ⟨hw, hps, hpn, hpd, hbase⟩)
  obtain ⟨τ, hr, hout⟩ :=
    dimensionGraphLength_positive_run
      s G bits n (n + gates * 4) B
      hB hd₀ hd₁ hbinary hGraph
      hacceptedBounds σ
      (by simpa [σ, y, hy] using
        (show σ.inp = y.length :: y by rfl))
      hinput hGuard haccepted
  refine ⟨τ, ?_, ?_⟩
  · simpa [σ, y, hy] using hr
  · simpa [dimensionGraphLengthOutputWords,
      σ, initEnv] using hout

end HZDimensionGraphLengthAllWordInitial
end FairDivision.FE.Hardness
