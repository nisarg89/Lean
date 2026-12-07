import ArithmeticPrograms.RAM.FiniteRamToTM
import FairDivision.Markets.HyllandZeckhauser.Market.GraphInput.HardnessMarketTotalGraphOptionCompiledRAM
import Lax759944Proofs.Encoding
import Mathlib.Tactic

/-! One finite TM2 for either the empty graph word or a canonical graph word. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace FairDivision.FE.Hardness.MarketTotalGraphOptionTM2

open Lax759944.BinaryWordEncoding Lax759944.RamPolytime
open LiteralBitEmitterRAM MarketTotalGraphOptionInitialRAM MarketTotalGraphOptionCompiledRAM
open Polynomial

variable (s : ThresholdMarketScale)

noncomputable def legacyTimePolynomial : Polynomial ℕ :=
  C 18 * (C (layout s).const * timePolynomial s + 1) + C 6 * (X + 1) + C 26

private theorem input_output_fit (j : Job) :
    FitsInWords ((wordPolynomial s).eval (bitSize (inputWords j)))
      ((inputWords j).length :: inputWords j ++ outputWords s j) := by
  let x := inputWords j
  let P := bitSize x
  have hlarge : P + 7 ≤ (wordPolynomial s).eval P := by
    rw [wordPolynomial_eval]
    omega
  have hpow : 2 ^ (P + 1) ≤ 2 ^ (wordPolynomial s).eval P :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have htwo : 2 ≤ 2 ^ (wordPolynomial s).eval P := by
    simpa only [pow_one] using
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
        (show 1 ≤ (wordPolynomial s).eval P from by omega)
  intro a ha
  rcases List.mem_cons.mp ha with rfl | htail
  · exact (Lax759944Proofs.Encoding.length_lt_two_pow_bitSize_add_one x).trans_le hpow
  · rcases List.mem_append.mp htail with hin | hout
    · exact (Lax759944Proofs.Encoding.mem_lt_two_pow_bitSize_add_one hin).trans_le hpow
    · cases j with
      | none => simp [outputWords] at hout
      | some j =>
        by_cases hG : j.graph.IsAdmissible
        · simp only [outputWords, MarketGuardedGraphTM2.outputWords, hG, ↓reduceDIte] at hout
          obtain ⟨b, _, rfl⟩ := List.mem_map.mp hout
          change bitWord b < 2 ^ (wordPolynomial s).eval P
          have hb : bitWord b ≤ 1 := by cases b <;> decide
          exact (Nat.lt_succ_of_le hb).trans_le htwo
        · simp [outputWords, MarketGuardedGraphTM2.outputWords, hG] at hout

/-- The same compiled option machine, transported by the checked uniform finite lowering. -/
noncomputable def totalGraphOptionMarketFiniteComputer :
    FairDivision.Optimization.FiniteTM2.FiniteComputer
      (fun j : Job => encode (inputWords j)) encode (outputWords s) := by
  apply Classical.choice
  apply FairDivision.Optimization.FiniteRamToTM.of_uniform_current_runs
    inputWords id (outputWords s) (program s) (wordPolynomial s)
    (C (layout s).const * timePolynomial s + 1)
  intro j
  refine ⟨input_output_fit s j, ?_⟩
  intro width hWidth
  obtain ⟨t, ht, hRun⟩ := runsTo_atWidth s j width
    ((required_width_le_polynomial s j).trans hWidth)
  refine ⟨t, ?_, hRun⟩
  have hTime := sourceTime_le_polynomial s j
  simp only [eval_add, eval_mul, eval_C, eval_one]
  exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hTime) 1)

/-- The same literal graph and market encodings in the legacy machine interface. -/
noncomputable def totalGraphOptionMarketTM2 :
    Turing.TM2ComputableInPolyTime
      (fun j : Job => encode (inputWords j)) encode (outputWords s) :=
  (totalGraphOptionMarketFiniteComputer s).toTM2ComputableInPolyTime

theorem totalGraphOptionMarket_finitePolytime :
    FairDivision.Optimization.FiniteTM2.FinitePolytime
      (fun j : Job => encode (inputWords j)) encode (outputWords s) :=
  ⟨totalGraphOptionMarketFiniteComputer s⟩

end FairDivision.FE.Hardness.MarketTotalGraphOptionTM2
