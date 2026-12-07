import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZGuardedGraphWordTotalRAM
import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZGraphWordAnswerInitialRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Writer.HardnessMarketTotalWorkspaceSelector
import Mathlib.Tactic

/-!
# Public input-derived workspace for guarded graph/HZ answers

The physical decoder's zeroed arrays are selected from the public
graph word. Admissible graphs receive the existing market/HZ workspace;
degree-invalid graphs receive only the six arrays used by the graph
guard. This is an initial-memory map, not a graph-dependent command.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZGuardedGraphWorkspaceSelector

open LiteralBitEmitterRAM
open HZGraphWordPreprocessorRAM
open MarketTotalWorkspaceSelector

variable (s : ThresholdMarketScale)

/-- The rejected branch needs enough width for a dense graph scan and
the two framed public words, but no market or rational decoder cells. -/
def rejectedGraphHZWordBound
    (graphBits answerBits : List Bool) : ℕ :=
  10 * (graphBits.length + answerBits.length + 2) ^ 2 + 11

/-- Select zeroed array capacities from a public Boolean graph word. -/
noncomputable def totalGraphHZExt
    (graphBits : List Bool) (a : String) : ℕ :=
  match decodeThresholdGraphPrefix graphBits with
  | some ⟨n, (G, [])⟩ =>
      if hn : n ≤ graphBits.length then
        if hG : G.IsAdmissible then
          graphHZAnswerExt s G a
        else graphGuardExt n a
      else 0
  | _ => 0

/-- Select a word bound for the same fixed program on either branch. -/
noncomputable def totalGraphHZWordBound
    (graphBits answerBits : List Bool) : ℕ :=
  match decodeThresholdGraphPrefix graphBits with
  | some ⟨n, (G, [])⟩ =>
      if hn : n ≤ graphBits.length then
        if hG : G.IsAdmissible then
          graphHZAnswerWordBound s G hG answerBits
        else rejectedGraphHZWordBound graphBits answerBits
      else rejectedGraphHZWordBound graphBits answerBits
  | _ => rejectedGraphHZWordBound graphBits answerBits

/-- On a canonical admissible graph, the selector agrees exactly with
the earlier concrete graph/HZ initial state. -/
theorem totalGraphHZExt_on_admissible
    {n : ℕ} (G : ThresholdGraph n)
    (hG : G.IsAdmissible) (a : String) :
    totalGraphHZExt s (thresholdGraphBits G) a =
      graphHZAnswerExt s G a := by
  have hn := thresholdGraphBits_vertex_le_length G
  have hDecode := decodeThresholdGraphPrefix_append G []
  simp only [List.append_nil] at hDecode
  simp [totalGraphHZExt, hDecode, hn, hG]

theorem totalGraphHZWordBound_on_admissible
    {n : ℕ} (G : ThresholdGraph n)
    (hG : G.IsAdmissible) (answerBits : List Bool) :
    totalGraphHZWordBound s
        (thresholdGraphBits G) answerBits =
      graphHZAnswerWordBound s G hG answerBits := by
  have hn := thresholdGraphBits_vertex_le_length G
  have hDecode := decodeThresholdGraphPrefix_append G []
  simp only [List.append_nil] at hDecode
  simp [totalGraphHZWordBound, hDecode, hn, hG]

/-- On a canonical rejected graph, only the guard arrays are present. -/
theorem totalGraphHZExt_on_rejected
    {n : ℕ} (G : ThresholdGraph n)
    (hG : ¬ G.IsAdmissible) (a : String) :
    totalGraphHZExt s (thresholdGraphBits G) a =
      graphGuardExt n a := by
  have hn := thresholdGraphBits_vertex_le_length G
  have hDecode := decodeThresholdGraphPrefix_append G []
  simp only [List.append_nil] at hDecode
  simp [totalGraphHZExt, hDecode, hn, hG]

theorem totalGraphHZWordBound_on_rejected
    {n : ℕ} (G : ThresholdGraph n)
    (hG : ¬ G.IsAdmissible) (answerBits : List Bool) :
    totalGraphHZWordBound s
        (thresholdGraphBits G) answerBits =
      rejectedGraphHZWordBound
        (thresholdGraphBits G) answerBits := by
  have hn := thresholdGraphBits_vertex_le_length G
  have hDecode := decodeThresholdGraphPrefix_append G []
  simp only [List.append_nil] at hDecode
  simp [totalGraphHZWordBound, hDecode, hn, hG]

end HZGuardedGraphWorkspaceSelector

namespace ThresholdMarketScale

export HZGuardedGraphWorkspaceSelector
  (totalGraphHZExt totalGraphHZWordBound totalGraphHZExt_on_admissible
    totalGraphHZWordBound_on_admissible totalGraphHZExt_on_rejected totalGraphHZWordBound_on_rejected)

end ThresholdMarketScale
end FairDivision.FE.Hardness
