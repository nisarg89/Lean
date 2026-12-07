import FairDivision.Markets.HyllandZeckhauser.Market.GraphInput.HardnessMarketGuardedPhysicalRAM
import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphAdmissibilityGuardPolynomial
import FairDivision.Markets.HyllandZeckhauser.Market.Writer.HardnessMarketWriterCostPolynomial
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessIMPWordBoundMonotone
import Lax109476Proofs.RamTransfer
import Lax109476Proofs.RamAutomaticLayout
import Mathlib.Tactic

/-!
# One compiled RAM for accepted and rejected graph words

The fixed guarded program is compiled once. Its initial arrays are a
function of the public graph word. Both graph-promise branches have
uniform polynomial source time and machine-word width.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax808846Proofs.Compile
open LiteralBitEmitterRAM
open MarketTotalWorkspaceSelector
open Polynomial

variable (s : ThresholdMarketScale)

def guardedPhysicalMarketLayout : Layout :=
  Lax109476Proofs.RamAutomaticLayout.layout
    s.guardedPhysicalMarketProgram

theorem guardedPhysicalMarketLayout_ok :
    Com.Ok s.guardedPhysicalMarketLayout
      s.guardedPhysicalMarketProgram := by
  exact Lax109476Proofs.RamAutomaticLayout.layout_ok
    s.guardedPhysicalMarketProgram

def guardedPhysicalMarketRAM : Lax808846.Ram.Program :=
  compileProgram s.guardedPhysicalMarketLayout
    s.guardedPhysicalMarketProgram

/-- A common source count for either outcome of the degree check. -/
def guardedPhysicalMarketTime (n : ℕ) : ℕ :=
  3 + s.guardedGraphMarketCost n

theorem guardedGraphMarketRejectCost_le (n : ℕ) :
    GraphWordAdmissibilityGuardRAM.readGraphWordAndCheckCost n + 2 + 5 ≤
      s.guardedGraphMarketCost n := by
  unfold guardedGraphMarketCost marketWriterPolynomialCost
  omega

theorem guardedPhysicalMarket_initial_run
    {n : ℕ} (G : ThresholdGraph n) :
    let x := bitWords (thresholdGraphBits G)
    let B := s.totalMarketWordBound
      (thresholdGraphBits G)
    ∃ τ,
      Run B s.guardedPhysicalMarketProgram
        (initEnv
          (s.totalMarketExt (thresholdGraphBits G))
          (x.length :: x)) τ
        (s.guardedPhysicalMarketTime n) ∧
      τ.inp = [] ∧
      τ.out =
        (if hG : G.IsAdmissible then
          bitWords
            (FairDivision.FE.rationalInstanceBits
              (s.marketValueFinOffset G hG))
         else []) := by
  by_cases hG : G.IsAdmissible
  · obtain ⟨τ, hr, hin, hout⟩ :=
      s.guardedPhysicalMarket_accept_initial
        G hG
    refine ⟨τ, ?_, hin, ?_⟩
    · simpa [guardedPhysicalMarketTime] using hr
    · simpa [hG] using hout
  · obtain ⟨τ, hr, hin, hout⟩ :=
      s.guardedPhysicalMarket_reject_initial
        G hG
    refine ⟨τ, ?_, hin, ?_⟩
    · exact hr.mono (Nat.add_le_add_left (s.guardedGraphMarketRejectCost_le n) 3)
    · simpa [hG] using hout

/-- Source time is bounded by a literal polynomial in the graph-word
length, including the rejected branch. -/
noncomputable def guardedPhysicalMarketTimePolynomial :
    Polynomial ℕ :=
  C 3 + C 300 * (X + 1) ^ 2 + C 2 + C 4 +
    s.marketWriterCostPolynomial

theorem guardedPhysicalMarketTime_le_polynomial
    {n : ℕ} (G : ThresholdGraph n) :
    s.guardedPhysicalMarketTime n ≤
      (s.guardedPhysicalMarketTimePolynomial).eval
        (bitWords (thresholdGraphBits G)).length := by
  have hguard :=
    GraphWordAdmissibilityGuardRAM.readGraphWordAndCheckCost_quadratic n
  have hmarket :=
    s.marketWriterCost_le_polynomial n
  have hn : n ≤
      (bitWords (thresholdGraphBits G)).length := by
    simpa [bitWords] using
      thresholdGraphBits_vertex_le_length G
  have hmarketMono :=
    s.marketWriterCostPolynomial_mono hn
  have hdim := Nat.pow_le_pow_left (Nat.add_le_add_right hn 1) 2
  have hguardMono := hguard.trans (Nat.mul_le_mul_left 300 hdim)
  have hmarketBound := hmarket.trans hmarketMono
  simp only [guardedPhysicalMarketTimePolynomial, guardedPhysicalMarketTime, guardedGraphMarketCost,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]
  omega

/-- Exact RAM output from the all-graph public input, at every large
enough numeric simulation width. -/
theorem guardedPhysicalMarketRAM_runsTo_atWidth
    {n : ℕ} (G : ThresholdGraph n)
    (w : ℕ)
    (hw : Nat.size
        (s.totalMarketWordBound
          (thresholdGraphBits G)) +
      Lax109476Proofs.RamTransfer.layoutAllowance
        s.guardedPhysicalMarketLayout ≤ w) :
    let x := bitWords (thresholdGraphBits G)
    ∃ t ≤ s.guardedPhysicalMarketLayout.const *
        s.guardedPhysicalMarketTime n + 1,
      Lax808846.Ram.RunsTo w
        s.guardedPhysicalMarketRAM
        (x.length :: x)
        (if hG : G.IsAdmissible then
          bitWords
            (FairDivision.FE.rationalInstanceBits
              (s.marketValueFinOffset G hG))
         else []) t := by
  let x := bitWords (thresholdGraphBits G)
  let B := s.totalMarketWordBound
    (thresholdGraphBits G)
  let W := Nat.size B
  obtain ⟨τ, hrun, _, hout⟩ :=
    s.guardedPhysicalMarket_initial_run G
  have hlen : x.length = (thresholdGraphBits G).length := by simp [x, bitWords]
  have hxPos : 0 < x.length := by simp [hlen, thresholdGraphBits_length]
  have hdecode : decodeThresholdGraphPrefix (thresholdGraphBits G) = some ⟨n, G, []⟩ := by
    simpa only [List.append_nil] using decodeThresholdGraphPrefix_append G []
  have hlenB : x.length < B := by
    by_cases hG : G.IsAdmissible
    · have hB : B = s.marketWriterPhysicalWordBound G := by
        simp [B, MarketTotalWorkspaceSelector.totalMarketWordBound, hdecode, hG,
          thresholdGraphBits_vertex_le_length G]
      rw [hB, hlen]
      exact (s.marketWriterPhysicalWordBound_conditions G).1
    · have hB : B = 10 * ((thresholdGraphBits G).length + 1) ^ 2 + 11 := by
        simp [B, MarketTotalWorkspaceSelector.totalMarketWordBound, hdecode, hG]
      rw [hB, hlen]
      nlinarith
  have hB1 : 1 < B := by omega
  have hpow : B < 2 ^ W := Nat.lt_size_self B
  have hW : 0 < W := by
    by_contra hz
    have hzero : W = 0 := by omega
    rw [hzero] at hpow
    norm_num at hpow
    omega
  have hfit : s.guardedPhysicalMarketLayout.FitsWords (2 ^ W) w :=
    Lax109476Proofs.RamTransfer.layout_fits hW hw
  have hinputB : ∀ u ∈ x.length :: x, u < B := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hbit
    · exact hlenB
    · dsimp [x, bitWords] at hbit
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hbit
      cases b <;> simp [bitWord] <;> omega
  have hrunW : Run (2 ^ W)
      s.guardedPhysicalMarketProgram
      (initEnv
        (s.totalMarketExt (thresholdGraphBits G))
        (x.length :: x)) τ
      (s.guardedPhysicalMarketTime n) :=
    IMPWordBoundMonotone.Run.monoBound
      hpow.le hrun
  obtain ⟨k, hk, hbs⟩ := hrunW
  obtain ⟨t, ht, hmachine⟩ :=
    Lax808846Proofs.Simulation.compileProgram_runsTo
      hfit s.guardedPhysicalMarketLayout_ok
      (fun u hu => (hinputB u hu).trans_le hpow.le)
      hbs
  refine ⟨t, ?_, ?_⟩
  · exact ht.trans
      (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ hk) 1)
  · simpa [guardedPhysicalMarketRAM, hout]
      using hmachine

end ThresholdMarketScale
end FairDivision.FE.Hardness
