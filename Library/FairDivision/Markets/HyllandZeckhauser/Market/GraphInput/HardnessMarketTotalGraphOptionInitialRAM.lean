import FairDivision.Markets.HyllandZeckhauser.Market.GraphInput.HardnessMarketTotalGraphOptionRAM
import FairDivision.Markets.HyllandZeckhauser.Market.GraphInput.HardnessMarketGuardedGraphWords
import FairDivision.Markets.HyllandZeckhauser.Market.Writer.HardnessMarketTotalWorkspaceSelector
import FairDivision.Markets.HyllandZeckhauser.Market.Writer.HardnessMarketWriterCostPolynomial
import Mathlib.Tactic

/-!
# Zeroed initial memory for the option-valued graph input

The all-word circuit producer emits either a canonical graph word or
an empty word. A single fixed market program handles both. This file
chooses its polynomial zeroed array workspace from the public input
and proves its exact initial execution.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace FairDivision.FE.Hardness
namespace MarketTotalGraphOptionInitialRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open ThresholdMarketScale
open MarketTotalWorkspaceSelector
open GraphWordAdmissibilityGuardRAM

variable (s : ThresholdMarketScale)

abbrev Job := Option MarketGuardedGraphTM2.Job

def inputWords : Job → List ℕ
  | none => []
  | some j => MarketGuardedGraphTM2.inputWords j

noncomputable def outputWords : Job → List ℕ
  | none => []
  | some j => MarketGuardedGraphTM2.outputWords s j

noncomputable def initialExt (j : Job) (a : String) : ℕ :=
  match j with
  | none => 0
  | some x =>
      s.totalMarketExt (thresholdGraphBits x.graph) a

noncomputable def wordBound (j : Job) : ℕ :=
  match j with
  | none => 11
  | some x =>
      s.totalMarketWordBound (thresholdGraphBits x.graph)

/-- The option-shaped source time is a common polynomial envelope for
all canonical graphs, with an explicit eight-step empty branch. -/
def sourceTime (j : Job) : ℕ :=
  match j with
  | none => 8
  | some x => 3 + 4 + s.guardedGraphMarketCost x.n

/-- One fixed command runs from the selected zeroed initial memory. -/
theorem initial_run (j : Job) :
    ∃ τ,
      Run (wordBound s j)
        s.totalGraphOptionMarketProgram
        (initEnv (initialExt s j)
          ((inputWords j).length :: inputWords j))
        τ (sourceTime s j) ∧
      τ.inp = [] ∧
      τ.out = outputWords s j := by
  cases j with
  | none =>
      change ∃ τ, Run 11 s.totalGraphOptionMarketProgram (initEnv (fun _ => 0) [0]) τ 8 ∧
        τ.inp = [] ∧ τ.out = []
      exact s.totalGraphOptionMarket_empty_run 11 (by omega)
  | some j =>
      let x := bitWords (thresholdGraphBits j.graph)
      let B := s.totalMarketWordBound
        (thresholdGraphBits j.graph)
      let σ := initEnv
        (s.totalMarketExt
          (thresholdGraphBits j.graph))
        (x.length :: x)
      have hdecode : decodeThresholdGraphPrefix (thresholdGraphBits j.graph) =
          some ⟨j.n, j.graph, []⟩ := by
        simpa only [List.append_nil] using decodeThresholdGraphPrefix_append j.graph []
      by_cases hG : j.graph.IsAdmissible
      · have hExt :
            s.totalMarketExt
                (thresholdGraphBits j.graph) =
              s.marketWriterExt j.graph := by
          funext a
          exact s.totalMarketExt_on_canonical
            j.graph hG a
        have hB : B =
            s.marketWriterPhysicalWordBound
              j.graph := by
          simp [B, totalMarketWordBound,
            hdecode, hG,
            thresholdGraphBits_vertex_le_length
              j.graph]
        have hfit :=
          s.marketWriterPhysicalWordBound_conditions j.graph
        rw [← hB] at hfit
        rcases hfit with
          ⟨_, hbinary, hgraph, h6,
            huniform, hmarket, hsquare, hwire⟩
        have hbounded : σ.InpBounded B := by
          change (initEnv (s.totalMarketExt (thresholdGraphBits j.graph)) (x.length :: x)).InpBounded B
          rw [hB, hExt]
          exact
            s.marketWriterPhysicalInput_bounded j.graph
        have hw :
            s.GraphWordWorkspace j.graph σ := by
          change s.GraphWordWorkspace j.graph
            (initEnv (s.totalMarketExt (thresholdGraphBits j.graph)) (x.length :: x))
          rw [hExt]
          exact
            s.marketWriter_lengthFramed_workspace
              j.graph hG
        obtain ⟨τ, hr, hin, hout⟩ :=
          (s.totalGraphOptionMarket_accept_spec
            j.graph hG hbinary hgraph h6
            huniform hmarket hsquare hwire)
            σ ⟨rfl, hbounded, hw⟩
        refine ⟨τ, ?_, hin, ?_⟩
        · change Run B s.totalGraphOptionMarketProgram σ τ (3 + 4 + s.guardedGraphMarketCost j.n)
          exact hr
        · simpa [outputWords, hG,
            MarketGuardedGraphTM2.outputWords,
            σ, initEnv] using hout
      · have hB : B =
            10 * ((thresholdGraphBits j.graph).length +
              1) ^ 2 + 11 := by
          simp [B, totalMarketWordBound,
            hdecode, hG]
        have hB3 : 3 < B := by rw [hB]; omega
        have hn : j.n ≤
            (thresholdGraphBits j.graph).length :=
          thresholdGraphBits_vertex_le_length j.graph
        have hbinary :
            2 ^ (Nat.size j.n + 1) < B := by
          have hb :=
            two_pow_natSize_succ_le_linear j.n
          rw [hB]
          nlinarith [Nat.mul_le_mul hn hn]
        have hgraph :
            j.n * j.n + j.n + 1 < B := by
          rw [hB]
          nlinarith [Nat.mul_le_mul hn hn]
        have hinput : σ.InpBounded B := by
          intro v hv
          simp only [σ, initEnv,
            List.mem_cons] at hv
          rcases hv with rfl | hbit
          · rw [hB]
            simp [x, bitWords]
            nlinarith
          · obtain ⟨b, _, rfl⟩ :=
              List.mem_map.mp hbit
            cases b <;> simp [bitWord] <;> omega
        have hw : GuardWorkspace j.graph σ := by
          have hExt (a : String) :
              s.totalMarketExt
                  (thresholdGraphBits j.graph) a =
                graphGuardExt j.n a :=
            s.totalMarketExt_on_nonadmissible
              j.graph hG a
          unfold GuardWorkspace
          simp [σ, initEnv, hExt, graphGuardExt]
        obtain ⟨τ, hr, hin, hout⟩ :=
          s.totalGraphOptionMarket_reject_run
            j.graph hG hbinary hgraph hB3
            σ rfl hinput hw
        refine ⟨τ, ?_, hin, ?_⟩
        · have hcost := Nat.add_le_add_left (s.guardedGraphMarketRejectCost_le j.n) (3 + 4)
          change Run B s.totalGraphOptionMarketProgram σ τ (3 + 4 + s.guardedGraphMarketCost j.n)
          exact hr.mono hcost
        · simpa [outputWords, hG,
            MarketGuardedGraphTM2.outputWords,
            σ, initEnv] using hout

end MarketTotalGraphOptionInitialRAM

namespace ThresholdMarketScale

export MarketTotalGraphOptionInitialRAM (initialExt wordBound sourceTime initial_run)

end ThresholdMarketScale
end FairDivision.FE.Hardness
