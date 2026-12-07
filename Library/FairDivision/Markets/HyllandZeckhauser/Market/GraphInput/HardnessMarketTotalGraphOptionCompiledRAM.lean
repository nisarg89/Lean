import FairDivision.Markets.HyllandZeckhauser.Market.GraphInput.HardnessMarketTotalGraphOptionInitialRAM
import Complexitylib.Asymptotics
import Lax759944Proofs.Encoding
import Mathlib.Tactic

/-! A single compiled RAM program covers the empty and canonical graph options. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace FairDivision.FE.Hardness.MarketTotalGraphOptionCompiledRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning Lax808846Proofs.Compile
open Lax759944.BinaryWordEncoding
open LiteralBitEmitterRAM ThresholdMarketScale MarketTotalGraphOptionInitialRAM Polynomial

variable (s : ThresholdMarketScale)

def layout : Layout :=
  Lax109476Proofs.RamAutomaticLayout.layout s.totalGraphOptionMarketProgram

theorem layout_ok : Com.Ok (layout s) s.totalGraphOptionMarketProgram :=
  Lax109476Proofs.RamAutomaticLayout.layout_ok s.totalGraphOptionMarketProgram

def program : Lax808846.Ram.Program :=
  compileProgram (layout s) s.totalGraphOptionMarketProgram

/-- A source-time polynomial for either branch of the option input. -/
noncomputable def timePolynomial : Polynomial ℕ :=
  C 4 + s.guardedPhysicalMarketTimePolynomial

theorem sourceTime_le_polynomial (j : Job) :
    s.sourceTime j ≤ (timePolynomial s).eval (bitSize (inputWords j)) := by
  cases j with
  | none =>
    simp only [sourceTime, timePolynomial, guardedPhysicalMarketTimePolynomial, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one]
    omega
  | some j =>
    let x := inputWords (some j)
    have hlen : x.length ≤ bitSize x := Lax759944Proofs.Encoding.length_le_bitSize x
    have hraw : s.guardedPhysicalMarketTime j.n ≤ (s.guardedPhysicalMarketTimePolynomial).eval x.length :=
      s.guardedPhysicalMarketTime_le_polynomial j.graph
    have htime := hraw.trans
      (Complexity.polynomial_eval_mono_nat s.guardedPhysicalMarketTimePolynomial hlen)
    change 3 + 4 + s.guardedGraphMarketCost j.n ≤ (timePolynomial s).eval (bitSize x)
    simp only [timePolynomial, Polynomial.eval_add, Polynomial.eval_C, guardedPhysicalMarketTime] at *
    omega

/-- The shared graph width plus the option program's fixed compiler layout. -/
noncomputable def wordPolynomial : Polynomial ℕ :=
  MarketGuardedGraphTM2.wordPolynomial s +
    C (Lax109476Proofs.RamTransfer.layoutAllowance (layout s) + 30)

theorem wordPolynomial_eval (P : ℕ) :
    (wordPolynomial s).eval P =
      s.marketWriterInputWordLimit P + P + 10 +
        Lax109476Proofs.RamTransfer.layoutAllowance s.physicalMarketWriterLayout +
        20 * (P + 1) ^ 2 + 20 +
        Lax109476Proofs.RamTransfer.layoutAllowance s.guardedPhysicalMarketLayout +
        (Lax109476Proofs.RamTransfer.layoutAllowance (layout s) + 30) := by
  simp only [wordPolynomial, Polynomial.eval_add, Polynomial.eval_C,
    MarketGuardedGraphTM2.wordPolynomial_eval]

theorem required_width_le_polynomial (j : Job) :
    Nat.size (s.wordBound j) +
      Lax109476Proofs.RamTransfer.layoutAllowance (layout s) ≤
      (wordPolynomial s).eval (bitSize (inputWords j)) := by
  rw [wordPolynomial_eval]
  cases j with
  | none =>
    have hsize : Nat.size 11 ≤ 11 := Lax109476Proofs.RationalSizeBounds.size_le_self _
    change Nat.size 11 + _ ≤ _
    omega
  | some j =>
    let P := bitSize (inputWords (some j))
    let L := (thresholdGraphBits j.graph).length
    have hsize : Nat.size (s.wordBound (some j)) ≤ s.wordBound (some j) :=
      Lax109476Proofs.RationalSizeBounds.size_le_self _
    have hraw : s.wordBound (some j) ≤
        s.marketWriterInputWordLimit L + 20 * (L + 1) ^ 2 + 20 :=
      s.totalMarketWordBound_le_inputEnvelope (thresholdGraphBits j.graph)
    have hlen : L ≤ P := by
      simpa only [L, P, inputWords, MarketGuardedGraphTM2.inputWords, bitWords, List.length_map]
        using Lax759944Proofs.Encoding.length_le_bitSize (inputWords (some j))
    have hmono := s.marketWriterWordLimit_mono hlen
    have hsq := Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) 2)
    change _ ≤ s.marketWriterInputWordLimit P + P + 10 + _ + 20 * (P + 1) ^ 2 + 20 + _ + _
    omega

/-- One compiled RAM at any adequate numeric simulation width. -/
theorem runsTo_atWidth (j : Job) (w : ℕ)
    (hw : Nat.size (s.wordBound j) + Lax109476Proofs.RamTransfer.layoutAllowance (layout s) ≤ w) :
    let x := inputWords j
    ∃ t ≤ (layout s).const * s.sourceTime j + 1,
      Lax808846.Ram.RunsTo w (program s) (x.length :: x) (outputWords s j) t := by
  let x := inputWords j
  let B := s.wordBound j
  let W := Nat.size B
  obtain ⟨τ, hrun, _, hout⟩ := s.initial_run j
  have hlen : x.length < B := by
    cases j with
    | none => change 0 < 11; decide
    | some j =>
      have hdecode : decodeThresholdGraphPrefix (thresholdGraphBits j.graph) =
          some ⟨j.n, j.graph, []⟩ := by
        simpa only [List.append_nil] using decodeThresholdGraphPrefix_append j.graph []
      have hlen : x.length = (thresholdGraphBits j.graph).length := by
        simp only [x, inputWords, MarketGuardedGraphTM2.inputWords, bitWords, List.length_map]
      by_cases hG : j.graph.IsAdmissible
      · have hB : B = s.marketWriterPhysicalWordBound j.graph := by
          simp [B, wordBound, totalMarketWordBound, hdecode, hG, thresholdGraphBits_vertex_le_length]
        rw [hB, hlen]
        exact (s.marketWriterPhysicalWordBound_conditions j.graph).1
      · have hB : B = 10 * ((thresholdGraphBits j.graph).length + 1) ^ 2 + 11 := by
          simp [B, wordBound, totalMarketWordBound, hdecode, hG]
        rw [hB, hlen]
        nlinarith
  have hB1 : 1 < B := by
    cases j with
    | none => change 1 < 11; decide
    | some j =>
      have hpos : 0 < x.length := by
        simp [x, inputWords, MarketGuardedGraphTM2.inputWords, bitWords, thresholdGraphBits_length]
      omega
  have hinputB : ∀ u ∈ x.length :: x, u < B := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hbit
    · exact hlen
    · cases j with
      | none => simp [x, inputWords] at hbit
      | some j =>
        change u ∈ (thresholdGraphBits j.graph).map bitWord at hbit
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hbit
        cases b <;> simp [bitWord] <;> omega
  have hpow : B < 2 ^ W := Nat.lt_size_self B
  have hW : 0 < W := by
    by_contra hz
    have hzero : W = 0 := by omega
    rw [hzero] at hpow
    norm_num at hpow
    omega
  have hfit : (layout s).FitsWords (2 ^ W) w := Lax109476Proofs.RamTransfer.layout_fits hW hw
  have hrunW : Run (2 ^ W) s.totalGraphOptionMarketProgram
      (initEnv (s.initialExt j) (x.length :: x)) τ (s.sourceTime j) :=
    IMPWordBoundMonotone.Run.monoBound hpow.le hrun
  obtain ⟨k, hk, hbs⟩ := hrunW
  obtain ⟨t, ht, hmachine⟩ := Lax808846Proofs.Simulation.compileProgram_runsTo
    hfit (layout_ok s) (fun u hu => (hinputB u hu).trans hpow) hbs
  exact ⟨t, ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hk) 1),
    by simpa only [program, hout] using hmachine⟩

end FairDivision.FE.Hardness.MarketTotalGraphOptionCompiledRAM
