import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZGuardedPhysicalTotalRAM
import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZGraphLengthGuardRAM
import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZGraphLengthAnswerFrame
import Mathlib.Tactic

/-!
# All-Boolean source to guarded graph/HZ answer RAM

The total Pure-Circuit graph producer gives either an empty graph word
or a canonical dense graph word for every Boolean source. A public
graph-length cell separates the empty branch from the trailing HZ
answer frame. The same fixed physical answer command terminates on
all these producer outputs, with an empty default on source rejection
or failed graph degree promise.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZAllBooleanSourceAnswerRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open HZGraphLengthAnswerFrame
open HZGraphLengthGuardRAM
open HZGuardedGraphWorkspaceSelector
open HZGuardedGraphBackendRAM
open CircuitTotalGraphRAMExecution
open HZGraphWordPreprocessorRAM
open MarketTotalWorkspaceSelector

variable (s : ThresholdMarketScale)

/-- Initial array extents selected solely from the public source word.
The empty graph branch needs no arrays at all. -/
noncomputable def sourceAnswerExt
    (source : List Bool) (a : String) : ℕ :=
  if totalGraphOutputWords source = [] then 0
  else
    match decodePureCircuitWord source with
    | some ⟨n, gates, C⟩ =>
        let G := thresholdGraphOfPureCircuit C
        if G.IsAdmissible then
          graphHZAnswerExt s G a
        else graphGuardExt (n + gates * 4) a
    | none => 0

/-- A public numeric word bound for the chosen output branch. -/
noncomputable def sourceAnswerWordBound
    (source bits : List Bool) : ℕ :=
  if totalGraphOutputWords source = [] then
    emptyGraphAnswerWordBound bits
  else
    match decodePureCircuitWord source with
    | some ⟨_, _, C⟩ =>
        s.totalGraphHZWordBound
          (thresholdGraphBits
            (thresholdGraphOfPureCircuit C)) bits
    | none => emptyGraphAnswerWordBound bits

/-- The branch-dependent source time of the one fixed answer command. -/
noncomputable def sourceAnswerTime
    (source bits : List Bool) : ℕ :=
  if totalGraphOutputWords source = [] then 9
  else
    match decodePureCircuitWord source with
    | some ⟨_, _, C⟩ =>
        5 + s.guardedPhysicalGraphHZTime
          (thresholdGraphOfPureCircuit C) bits
    | none => 9

/-- The exact numeric answer of the graph-length stage. -/
noncomputable def sourceAnswerWords
    (source bits : List Bool) : List ℕ :=
  if totalGraphOutputWords source = [] then []
  else
    match decodePureCircuitWord source with
    | some ⟨_, _, C⟩ =>
        guardedThresholdAnswerWords s
          (thresholdGraphOfPureCircuit C) bits
    | none => []

/-- The extra graph-length cell fits after adding two units of slack
above the branch's existing physical graph/HZ word bound. -/
theorem allSourceAnswer_input_bounded
    (source bits : List Bool) :
    let x := graphLengthAnswerPayload source bits
    let B := sourceAnswerWordBound s source bits + 2
    (initEnv (sourceAnswerExt s source)
      (x.length :: x)).InpBounded B := by
  classical
  let x := graphLengthAnswerPayload source bits
  change ∀ v ∈ x.length :: x, v < sourceAnswerWordBound s source bits + 2
  rcases totalGraphOutputWords_cases source with
    hempty | ⟨n, gates, C, hdecode, hgraph⟩
  · have hx : x = 0 :: bits.length :: bitWords bits :=
      graphLengthAnswerPayload_empty source bits hempty
    have hB : sourceAnswerWordBound s source bits =
        emptyGraphAnswerWordBound bits := by
      simp [sourceAnswerWordBound, hempty]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · rw [hx]
      simp [hB, emptyGraphAnswerWordBound, bitWords]
      nlinarith
    rw [hx] at hv
    rcases List.mem_cons.mp hv with rfl | hv
    · simp [hB, emptyGraphAnswerWordBound]
    rcases List.mem_cons.mp hv with rfl | hv
    · simp [hB, emptyGraphAnswerWordBound]
      nlinarith
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
    cases b <;> simp [bitWord, hB, emptyGraphAnswerWordBound] <;> omega
  · let G := thresholdGraphOfPureCircuit C
    let payload := graphHZPhysicalPayload G bits
    have hnonempty : totalGraphOutputWords source ≠ [] := by
      rw [hgraph]
      exact List.ne_nil_of_length_pos (canonicalGraphWord_positive G)
    have hx : x =
        (bitWords (thresholdGraphBits G)).length :: payload := by
      simp [x, graphLengthAnswerPayload, hgraph,
        payload, graphHZPhysicalPayload, G]
    have hB : sourceAnswerWordBound s source bits =
        s.totalGraphHZWordBound (thresholdGraphBits G) bits := by
      simp [sourceAnswerWordBound, hnonempty, hdecode, G]
    have hOld := s.totalGraphHZInitialInput_bounded G bits
    let B₀ := s.totalGraphHZWordBound
      (thresholdGraphBits G) bits
    have hpayload : payload.length < B₀ :=
      hOld payload.length (by
        simp [initEnv, payload])
    have hgraphLen :
        (bitWords (thresholdGraphBits G)).length ≤
          payload.length := by
      simp [payload, graphHZPhysicalPayload, bitWords]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · rw [hx]
      simp only [List.length_cons]
      dsimp [B₀] at hpayload
      omega
    rw [hx] at hv
    rcases List.mem_cons.mp hv with rfl | hv
    · dsimp [B₀] at hpayload
      omega
    · have hcell : v < B₀ :=
        hOld v (by
          simpa [initEnv, payload] using
            (List.mem_cons_of_mem payload.length hv))
      dsimp [B₀] at hcell
      omega

end HZAllBooleanSourceAnswerRAM

namespace ThresholdMarketScale
export HZAllBooleanSourceAnswerRAM
  (sourceAnswerExt sourceAnswerWordBound sourceAnswerTime sourceAnswerWords
    allSourceAnswer_input_bounded)
end ThresholdMarketScale
end FairDivision.FE.Hardness

namespace FairDivision.FE.Hardness.HZAllBooleanSourceAnswerTM2

open HZGraphLengthAnswerFrame HZAllBooleanSourceAnswerRAM

/-- The exact numeric tapes used by the all-Boolean answer stage. -/
structure Job where
  sourceBits : List Bool
  answerBits : List Bool

noncomputable def inputWords (j : Job) : List ℕ :=
  graphLengthAnswerPayload j.sourceBits j.answerBits

noncomputable def outputWords (j : Job) : List ℕ :=
  claimThreeReleaseScale.sourceAnswerWords
    j.sourceBits j.answerBits

end FairDivision.FE.Hardness.HZAllBooleanSourceAnswerTM2
