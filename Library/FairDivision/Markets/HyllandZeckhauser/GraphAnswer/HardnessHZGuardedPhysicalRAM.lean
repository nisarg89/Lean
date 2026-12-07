import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZGuardedGraphWorkspaceSelector
import Mathlib.Tactic

/-!
# Concrete physical RAM runs for guarded graph/HZ answers

One fixed RAM command starts from the public graph word followed by a
length-framed HZ answer. Its zeroed initial arrays and numeric word
bound are selected from the public graph word. The accepted branch
returns the threshold answer; the degree-invalid branch returns the
empty default.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZGuardedGraphWorkspaceSelector

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamInput
open LiteralBitEmitterRAM
open HZGraphWordPreprocessorRAM
open HZGuardedGraphBackendRAM
open GraphWordAdmissibilityGuardRAM
open MarketTotalWorkspaceSelector ThresholdMarketScale

variable (s : ThresholdMarketScale)

/-- The same physical program on every public graph and HZ answer. -/
def guardedPhysicalGraphHZAnswerRAM : Com :=
  .seq startInput (guardedGraphWordHZAnswerRAM s)

/-- The accepted initial state and output coincide with the released
threshold-answer decoder. -/
theorem guardedPhysicalGraphHZAnswer_accept_initial
    {n : ℕ} (G : ThresholdGraph n)
    (hG : G.IsAdmissible) (bits : List Bool) :
    let x := graphHZPhysicalPayload G bits
    let B := s.totalGraphHZWordBound
      (thresholdGraphBits G) bits
    ∃ τ, Run B (guardedPhysicalGraphHZAnswerRAM s)
        (initEnv
          (s.totalGraphHZExt (thresholdGraphBits G))
          (x.length :: x)) τ
        (3 + readGraphWordAndCheckCost n +
          acceptedGraphHZBackendCost s G bits + 5) ∧
      τ.out = bitWords
        (offsetHZToThresholdAnswerWord s
          (thresholdGraphBits G, bits)) := by
  let x := graphHZPhysicalPayload G bits
  let B := s.totalGraphHZWordBound
    (thresholdGraphBits G) bits
  let σ := initEnv
    (s.totalGraphHZExt (thresholdGraphBits G))
    (x.length :: x)
  have hExt : s.totalGraphHZExt
      (thresholdGraphBits G) =
        graphHZAnswerExt s G := by
    funext a
    exact s.totalGraphHZExt_on_admissible
      G hG a
  have hB : B = graphHZAnswerWordBound
      s G hG bits :=
    s.totalGraphHZWordBound_on_admissible
      G hG bits
  have hconditions := graphHZAnswerWordBound_conditions
    s G hG bits
  rw [← hB] at hconditions
  rcases hconditions with
    ⟨hbinary, hgraph, huniform,
      hmarket, hsquare, hparser,
      hB₀, hB₁, hB₂,
      hlowerN, hlowerD,
      hscaleN, hscaleD,
      hlen, _⟩
  have hInputBase : 3 < B := by
    rw [hB]
    dsimp [graphHZAnswerWordBound]
    omega
  have hinput : σ.InpBounded B := by
    simpa only [σ, hB, hExt, x] using graphHZInitialInput_bounded s G hG bits
  obtain ⟨υ, hrStart, hinυ, _, _,
      hboundedυ, _⟩ :=
    startInput_spec B x (by omega) σ
      ⟨rfl, hinput⟩
  have hwσ : s.GraphWordWorkspace G σ ∧
      σ.arrs "hz.price.s" =
        List.replicate (s.marketSize G) 0 ∧
      σ.arrs "hz.price.n" =
        List.replicate (s.marketSize G) 0 ∧
      σ.arrs "hz.price.d" =
        List.replicate (s.marketSize G) 0 ∧
      (σ.arrs "hz.highBases").length = n := by
    simpa only [σ, hExt, x] using graphHZInitialWorkspace s G hG bits
  rcases hwσ with ⟨hwσ, hpsσ,
    hpnσ, hpdσ, hbaseσ⟩
  have hwυ : s.GraphWordWorkspace G υ :=
    s.GraphWordWorkspace_of_run G hrStart hwσ
  have hpsυ : υ.arrs "hz.price.s" =
      List.replicate (s.marketSize G) 0 := by
    rw [hrStart.frame_arr "hz.price.s" (by decide)]
    exact hpsσ
  have hpnυ : υ.arrs "hz.price.n" =
      List.replicate (s.marketSize G) 0 := by
    rw [hrStart.frame_arr "hz.price.n" (by decide)]
    exact hpnσ
  have hpdυ : υ.arrs "hz.price.d" =
      List.replicate (s.marketSize G) 0 := by
    rw [hrStart.frame_arr "hz.price.d" (by decide)]
    exact hpdσ
  have hbaseυ : (υ.arrs "hz.highBases").length = n :=
    (MarketArrayLengthFrame.Run.array_length hrStart "hz.highBases").trans hbaseσ
  obtain ⟨τ, hrAnswer, houtτ⟩ :=
    guardedGraphWordHZAnswer_accept_run
      s G hG B bits hbinary hgraph
      (by omega) huniform hmarket hsquare
      hparser hB₀ hB₁ hB₂
      hlowerN hlowerD hscaleN hscaleD
      υ (by simpa only [x, graphHZPhysicalPayload] using hinυ)
      hboundedυ hwυ hpsυ hpnυ hpdυ hbaseυ
  refine ⟨τ, ?_, ?_⟩
  · exact (hrStart.seq hrAnswer).mono (by omega)
  · rw [houtτ, hrStart.out_eq (by decide)]
    rfl

/-- The same fixed initial program defaults on every canonical graph
that violates the positive bounded-degree market promise. -/
theorem guardedPhysicalGraphHZAnswer_reject_initial
    {n : ℕ} (G : ThresholdGraph n)
    (hG : ¬ G.IsAdmissible) (bits : List Bool) :
    let x := graphHZPhysicalPayload G bits
    let B := s.totalGraphHZWordBound
      (thresholdGraphBits G) bits
    ∃ τ, Run B (guardedPhysicalGraphHZAnswerRAM s)
        (initEnv
          (s.totalGraphHZExt (thresholdGraphBits G))
          (x.length :: x)) τ
        (3 + readGraphWordAndCheckCost n + 5) ∧
      τ.out = [] := by
  let x := graphHZPhysicalPayload G bits
  let L := (thresholdGraphBits G).length
  let A := bits.length
  let B := s.totalGraphHZWordBound
    (thresholdGraphBits G) bits
  let σ := initEnv
    (s.totalGraphHZExt (thresholdGraphBits G))
    (x.length :: x)
  have hExt : s.totalGraphHZExt
      (thresholdGraphBits G) = graphGuardExt n := by
    funext a
    exact s.totalGraphHZExt_on_rejected G hG a
  have hB : B = 10 * (L + A + 2) ^ 2 + 11 :=
    s.totalGraphHZWordBound_on_rejected G hG bits
  let k := L + A + 2
  have hOne : 1 ≤ k := by dsimp [k]; omega
  have hLinear : k ≤ k ^ 2 := by
    simpa only [pow_two, Nat.mul_one] using Nat.mul_le_mul_left k hOne
  have hnLe : n ≤ k := by
    dsimp [k]
    exact (thresholdGraphBits_vertex_le_length G).trans (by omega)
  have hBudget : 3 < B := by rw [hB]; omega
  have hbinary : 2 ^ (Nat.size n + 1) < B := by
    have hb := two_pow_natSize_succ_le_linear n
    rw [hB]
    change _ < 10 * k ^ 2 + 11
    omega
  have hgraph : n * n + n + 1 < B := by
    have hSquare : n * n ≤ k ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul hnLe hnLe
    rw [hB]
    change _ < 10 * k ^ 2 + 11
    omega
  have hlen : x.length < B := by
    have hx : x.length ≤ k := by
      simp only [x, graphHZPhysicalPayload, bitWords, List.length_cons, List.length_append,
        List.length_map, k, L, A]
      omega
    rw [hB]
    change _ < 10 * k ^ 2 + 11
    omega
  have hinput : σ.InpBounded B := by
    intro v hv
    simp only [σ, initEnv, List.mem_cons] at hv
    rcases hv with rfl | hword
    · exact hlen
    dsimp [x, graphHZPhysicalPayload] at hword
    rcases List.mem_append.mp hword with hgraphWord | htail
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hgraphWord
      cases b <;> simp [bitWord] <;> omega
    · rcases List.mem_cons.mp htail with rfl | hbit
      · have hAnswerLen : bits.length ≤ k := by dsimp [k, A]; omega
        rw [hB]
        change _ < 10 * k ^ 2 + 11
        omega
      · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hbit
        cases b <;> simp [bitWord] <;> omega
  obtain ⟨υ, hrStart, hinυ, _, _, _, _⟩ :=
    startInput_spec B x (by omega) σ
      ⟨rfl, hinput⟩
  have hwσ : GuardWorkspace G σ := by
    unfold GuardWorkspace
    simp [σ, initEnv, hExt, graphGuardExt]
  have hwυ : GuardWorkspace G υ := by
    rcases hwσ with ⟨he, ho, ht, hd, hOut, hIn⟩
    exact ⟨(MarketArrayLengthFrame.Run.array_length hrStart _).trans he,
      (MarketArrayLengthFrame.Run.array_length hrStart _).trans ho,
      (MarketArrayLengthFrame.Run.array_length hrStart _).trans ht,
      (MarketArrayLengthFrame.Run.array_length hrStart _).trans hd,
      (MarketArrayLengthFrame.Run.array_length hrStart _).trans hOut,
      (MarketArrayLengthFrame.Run.array_length hrStart _).trans hIn⟩
  obtain ⟨τ, hrReject, houtτ, _⟩ :=
    guardedGraphWordHZAnswer_reject_run
      s G hG B bits hbinary hgraph
      (by omega) υ
      (by simpa only [x, graphHZPhysicalPayload] using hinυ) hwυ
  refine ⟨τ, ?_, ?_⟩
  · exact (hrStart.seq hrReject).mono (by omega)
  · rw [houtτ, hrStart.out_eq (by decide)]
    rfl

end HZGuardedGraphWorkspaceSelector

namespace ThresholdMarketScale

export HZGuardedGraphWorkspaceSelector
  (guardedPhysicalGraphHZAnswerRAM guardedPhysicalGraphHZAnswer_accept_initial
    guardedPhysicalGraphHZAnswer_reject_initial)

end ThresholdMarketScale
end FairDivision.FE.Hardness
