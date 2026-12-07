import FairDivision.Markets.HyllandZeckhauser.Market.GraphInput.HardnessMarketGuardedGraphWordRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Writer.HardnessMarketTotalWorkspaceSelector
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketPolynomialWordBound
import Mathlib.Tactic

/-!
# Initial physical executions for the guarded market writer

The same command reads a framed canonical graph word on both branches.
The initial array extents are chosen from the public word and bounded
polynomially in its length. Admissible graphs emit the FE market;
degree-invalid graphs emit the empty public default.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM Lax109476Proofs.RamInput
open GraphWordAdmissibilityGuardRAM
open MarketTotalWorkspaceSelector

variable (s : ThresholdMarketScale)

def guardedPhysicalMarketProgram : Com :=
  .seq startInput s.guardedGraphMarketProgram

/-- The accepted branch uses the selected full workspace and the
existing full-market machine-word bound. -/
theorem guardedPhysicalMarket_accept_initial
    {n : ℕ} (G : ThresholdGraph n)
    (hG : G.IsAdmissible) :
    let x := bitWords (thresholdGraphBits G)
    let B := s.totalMarketWordBound
      (thresholdGraphBits G)
    ∃ τ,
      Run B s.guardedPhysicalMarketProgram
        (initEnv
          (s.totalMarketExt (thresholdGraphBits G))
          (x.length :: x)) τ
        (3 + s.guardedGraphMarketCost n) ∧
      τ.inp = [] ∧
      τ.out = bitWords
        (FairDivision.FE.rationalInstanceBits
          (s.marketValueFinOffset G hG)) := by
  let x := bitWords (thresholdGraphBits G)
  let B := s.totalMarketWordBound
    (thresholdGraphBits G)
  let σ := initEnv
    (s.totalMarketExt (thresholdGraphBits G))
    (x.length :: x)
  have hExt : s.totalMarketExt
      (thresholdGraphBits G) =
        s.marketWriterExt G := by
    funext a
    exact s.totalMarketExt_on_canonical G hG a
  have hdecode : decodeThresholdGraphPrefix (thresholdGraphBits G) = some ⟨n, G, []⟩ := by
    simpa only [List.append_nil] using decodeThresholdGraphPrefix_append G []
  have hB : B = s.marketWriterPhysicalWordBound G := by
    simp [B, totalMarketWordBound, hdecode, hG, thresholdGraphBits_vertex_le_length G]
  have hfit := s.marketWriterPhysicalWordBound_conditions G
  rw [← hB] at hfit
  rcases hfit with
    ⟨hlen, hbinary, hgraph, h6,
      huniform, hmarket, hsquare, hwire⟩
  have hinput : σ.InpBounded B := by
    change (initEnv (s.totalMarketExt (thresholdGraphBits G)) (x.length :: x)).InpBounded B
    rw [hB, hExt]
    exact s.marketWriterPhysicalInput_bounded G
  obtain ⟨υ, hrStart, hinυ, _, _, _, _⟩ :=
    startInput_spec B x (by omega) σ
      ⟨rfl, hinput⟩
  have houtυ := hrStart.out_eq (by decide)
  have hwσ : s.GraphWordWorkspace G σ := by
    change s.GraphWordWorkspace G
      (initEnv (s.totalMarketExt (thresholdGraphBits G)) (x.length :: x))
    rw [hExt]
    exact s.marketWriter_lengthFramed_workspace G hG
  have hwυ : s.GraphWordWorkspace G υ :=
    s.GraphWordWorkspace_of_run G hrStart hwσ
  obtain ⟨τ, hrMarket, hinτ, houtτ⟩ :=
    (s.guardedGraphMarketProgram_accept_spec
      G hG hbinary hgraph h6 huniform
      hmarket hsquare hwire []) υ
      ⟨by simpa [x] using hinυ, hwυ⟩
  refine ⟨τ, ?_, hinτ, ?_⟩
  · simpa only [guardedPhysicalMarketProgram, Nat.add_assoc] using
      hrStart.seq hrMarket
  · rw [houtτ, houtυ]
    simp [σ, initEnv]

/-- The short rejected branch needs only the six graph arrays. -/
theorem guardedPhysicalMarket_reject_initial
    {n : ℕ} (G : ThresholdGraph n)
    (hG : ¬ G.IsAdmissible) :
    let x := bitWords (thresholdGraphBits G)
    let B := s.totalMarketWordBound
      (thresholdGraphBits G)
    ∃ τ,
      Run B s.guardedPhysicalMarketProgram
        (initEnv
          (s.totalMarketExt (thresholdGraphBits G))
          (x.length :: x)) τ
        (3 +
          (readGraphWordAndCheckCost n + 2 + 5)) ∧
      τ.inp = [] ∧ τ.out = [] := by
  let x := bitWords (thresholdGraphBits G)
  let L := (thresholdGraphBits G).length
  let B := s.totalMarketWordBound
    (thresholdGraphBits G)
  let σ := initEnv
    (s.totalMarketExt (thresholdGraphBits G))
    (x.length :: x)
  have hn : n ≤ L := by
    simpa [L] using
      thresholdGraphBits_vertex_le_length G
  have hdecode : decodeThresholdGraphPrefix (thresholdGraphBits G) = some ⟨n, G, []⟩ := by
    simpa only [List.append_nil] using decodeThresholdGraphPrefix_append G []
  have hB : B = 10 * (L + 1) ^ 2 + 11 := by
    simp [B, L, totalMarketWordBound, hdecode, hG]
  have hB3 : 3 < B := by rw [hB]; omega
  have hbinary : 2 ^ (Nat.size n + 1) < B := by
    have hb := two_pow_natSize_succ_le_linear n
    rw [hB]
    nlinarith [Nat.mul_le_mul hn hn]
  have hgraph : n * n + n + 1 < B := by
    rw [hB]
    nlinarith [Nat.mul_le_mul hn hn]
  have hlen : x.length < B := by
    rw [hB]
    simp only [x, bitWords, List.length_map]
    nlinarith
  have hinput : σ.InpBounded B := by
    intro v hv
    simp only [σ, initEnv, List.mem_cons] at hv
    rcases hv with rfl | hbit
    · exact hlen
    · obtain ⟨b, _, rfl⟩ :=
        List.mem_map.mp hbit
      cases b <;> simp [bitWord] <;> omega
  obtain ⟨υ, hrStart, hinυ, _, _, _, _⟩ :=
    startInput_spec B x (by omega) σ
      ⟨rfl, hinput⟩
  have houtυ := hrStart.out_eq (by decide)
  have hworkspaceσ : GuardWorkspace G σ := by
    have hExt (a : String) :
        s.totalMarketExt (thresholdGraphBits G) a =
          graphGuardExt n a :=
      s.totalMarketExt_on_nonadmissible
        G hG a
    unfold GuardWorkspace
    simp [σ, initEnv, hExt, graphGuardExt]
  have hworkspaceυ : GuardWorkspace G υ := by
    rcases hworkspaceσ with
      ⟨he, ho, ht, hd, hod, hid⟩
    exact ⟨(MarketArrayLengthFrame.Run.array_length hrStart _).trans he,
      (MarketArrayLengthFrame.Run.array_length hrStart _).trans ho,
      (MarketArrayLengthFrame.Run.array_length hrStart _).trans ht,
      (MarketArrayLengthFrame.Run.array_length hrStart _).trans hd,
      (MarketArrayLengthFrame.Run.array_length hrStart _).trans hod,
      (MarketArrayLengthFrame.Run.array_length hrStart _).trans hid⟩
  obtain ⟨τ, hrReject, hinτ, houtτ⟩ :=
    s.guardedGraphMarketProgram_reject_run
      G hG hbinary hgraph hB3 [] υ
      (by simpa [x] using hinυ) hworkspaceυ
  refine ⟨τ, ?_, hinτ, ?_⟩
  · simpa only [guardedPhysicalMarketProgram, Nat.add_assoc] using
      hrStart.seq hrReject
  · rw [houtτ, houtυ]
    simp [σ, initEnv]

end ThresholdMarketScale
end FairDivision.FE.Hardness
