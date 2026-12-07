import FairDivision.Markets.HyllandZeckhauser.Market.GraphInput.HardnessMarketGuardedGraphWordRAM
import Lax109476Proofs.RamInput
import Mathlib.Tactic

/-!
# The empty graph output of the all-word circuit machine

The circuit-to-graph machine writes an empty numeric output on malformed
or cap-rejected source words. This fixed market command inspects the
outer length after `startInput` and returns the same empty default.
A nonempty canonical graph word enters the shared graph guard and then
the market writer.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamInput
open LiteralBitEmitterRAM MarketLocalCountExpr
open GraphWordAdmissibilityGuardRAM

variable (s : ThresholdMarketScale)

def totalGraphOptionMarketProgram : Com :=
  .seq startInput
    (.ite (.lt (.lit 0) (.var "input.remaining"))
      s.guardedGraphMarketProgram .skip)

/-- The empty graph word is a normal terminating input and produces
an empty market word. -/
theorem totalGraphOptionMarket_empty_run
    (B : ℕ) (hB : 1 < B) :
    ∃ τ,
      Run B s.totalGraphOptionMarketProgram
        (initEnv (fun _ => 0) [0]) τ 8 ∧
      τ.inp = [] ∧ τ.out = [] := by
  let σ := initEnv (fun _ => 0) [0]
  obtain ⟨υ, hrStart, hinυ, hremainυ,
      _, _, houtBound⟩ :=
    (startInput_spec B [] hB) σ
      ⟨rfl, by
        intro a ha
        simp [σ, initEnv] at ha
        omega⟩
  have hcond :
      (Cond.lt (.lit 0)
        (.var "input.remaining")).evalB B υ =
        some false := by
    have hzero : υ.vars "input.remaining" = 0 := by simpa using hremainυ
    have hv : υ.vars "input.remaining" < B := by rw [hzero]; omega
    simpa only [hzero, decide_false, Nat.lt_irrefl] using
      (evalB_condLt (evalB_lit (by omega : 0 < B)) (evalB_var hv))
  refine ⟨υ, ?_, hinυ, ?_⟩
  · have hrSkip : Run B
        (.ite (.lt (.lit 0)
          (.var "input.remaining"))
          s.guardedGraphMarketProgram .skip)
        υ υ 5 := by
      simpa [Cond.size, Expr.size] using
        Run.ite_false (c := s.guardedGraphMarketProgram)
          hcond (Run.skip (B := B) (σ := υ))
    simpa [totalGraphOptionMarketProgram] using
      hrStart.seq hrSkip
  · exact (hrStart.out_eq (by decide)).trans
      (by simp [σ, initEnv])

/-- A canonical graph word has positive physical length, so the total
entry point runs the same accepted guarded market command. -/
theorem totalGraphOptionMarket_accept_spec
    {n B : ℕ} (G : ThresholdGraph n)
    (hG : G.IsAdmissible)
    (hbinaryB : 2 ^ (Nat.size n + 1) < B)
    (hGraphB : n * n + n + 1 < B)
    (hB6 : 6 < B)
    (hUniform : uniformCountBound s ≤ B)
    (hmarketB : s.marketSize G < B)
    (hmarketSquareB :
      s.marketSize G * s.marketSize G < B)
    (hwireTwo : s.wireMultiplicity * 2 < B) :
    let x := bitWords (thresholdGraphBits G)
    Spec B
      (fun σ =>
        σ.inp = x.length :: x ∧
        σ.InpBounded B ∧
        s.GraphWordWorkspace G σ)
      s.totalGraphOptionMarketProgram
      (fun σ τ =>
        τ.inp = [] ∧
        τ.out = σ.out ++ bitWords
          (FairDivision.FE.rationalInstanceBits
            (s.marketValueFinOffset G hG)))
      (3 + 4 + s.guardedGraphMarketCost n) := by
  dsimp only
  let x := bitWords (thresholdGraphBits G)
  intro σ ⟨hinσ, hboundσ, hwσ⟩
  obtain ⟨υ, hrStart, hinυ, hremainυ,
      _, _, houtBound⟩ :=
    (startInput_spec B x (by omega)) σ
      ⟨hinσ, hboundσ⟩
  have hpositive : 0 < x.length := by
    simp [x, bitWords, thresholdGraphBits_length]
  have hcond :
      (Cond.lt (.lit 0)
        (.var "input.remaining")).evalB B υ =
        some true := by
    have hv : υ.vars "input.remaining" < B := by rwa [hremainυ]
    simpa [hremainυ, hpositive] using
      (evalB_condLt (evalB_lit (by omega : 0 < B)) (evalB_var hv))
  have hwυ : s.GraphWordWorkspace G υ :=
    s.GraphWordWorkspace_of_run G hrStart hwσ
  obtain ⟨τ, hrMarket, hinτ, houtτ⟩ :=
    (s.guardedGraphMarketProgram_accept_spec
      G hG hbinaryB hGraphB hB6
      hUniform hmarketB hmarketSquareB
      hwireTwo []) υ
      ⟨by simpa [x] using hinυ, hwυ⟩
  refine ⟨τ, ?_, hinτ, ?_⟩
  · have hrBranch : Run B
        (.ite (.lt (.lit 0)
          (.var "input.remaining"))
          s.guardedGraphMarketProgram .skip)
        υ τ (4 + s.guardedGraphMarketCost n) := by
      simpa [Cond.size, Expr.size] using
        Run.ite_true (d := .skip) hcond hrMarket
    simpa only [totalGraphOptionMarketProgram, Nat.add_assoc] using hrStart.seq hrBranch
  · rw [houtτ, hrStart.out_eq (by decide)]

/-- The nonadmissible complete graph still reads to the end but takes
the empty market branch. -/
theorem totalGraphOptionMarket_reject_run
    {n B : ℕ} (G : ThresholdGraph n)
    (hG : ¬ G.IsAdmissible)
    (hbinaryB : 2 ^ (Nat.size n + 1) < B)
    (hGraphB : n * n + n + 1 < B)
    (hB3 : 3 < B)
    (σ : Env)
    (hinσ : σ.inp =
      (bitWords (thresholdGraphBits G)).length ::
        bitWords (thresholdGraphBits G))
    (hboundσ : σ.InpBounded B)
    (hwσ : GuardWorkspace G σ) :
    ∃ τ,
      Run B s.totalGraphOptionMarketProgram σ τ
        (3 + 4 +
          (readGraphWordAndCheckCost n + 2 + 5)) ∧
      τ.inp = [] ∧ τ.out = σ.out := by
  let x := bitWords (thresholdGraphBits G)
  obtain ⟨υ, hrStart, hinυ, hremainυ,
      _, _, houtBound⟩ :=
    (startInput_spec B x (by omega)) σ
      ⟨hinσ, hboundσ⟩
  have hpositive : 0 < x.length := by
    simp [x, bitWords, thresholdGraphBits_length]
  have hcond :
      (Cond.lt (.lit 0)
        (.var "input.remaining")).evalB B υ =
        some true := by
    have hv : υ.vars "input.remaining" < B := by rwa [hremainυ]
    simpa [hremainυ, hpositive] using
      (evalB_condLt (evalB_lit (by omega : 0 < B)) (evalB_var hv))
  have hwυ : GuardWorkspace G υ := by
    rcases hwσ with ⟨he, ho, ht, hd, hod, hid⟩
    exact ⟨(MarketArrayLengthFrame.Run.array_length hrStart _).trans he,
      (MarketArrayLengthFrame.Run.array_length hrStart _).trans ho,
      (MarketArrayLengthFrame.Run.array_length hrStart _).trans ht,
      (MarketArrayLengthFrame.Run.array_length hrStart _).trans hd,
      (MarketArrayLengthFrame.Run.array_length hrStart _).trans hod,
      (MarketArrayLengthFrame.Run.array_length hrStart _).trans hid⟩
  obtain ⟨τ, hrMarket, hinτ, houtτ⟩ :=
    s.guardedGraphMarketProgram_reject_run
      G hG hbinaryB hGraphB hB3 [] υ
      (by simpa [x] using hinυ) hwυ
  refine ⟨τ, ?_, hinτ, ?_⟩
  · have hrBranch : Run B
        (.ite (.lt (.lit 0)
          (.var "input.remaining"))
          s.guardedGraphMarketProgram .skip)
        υ τ
          (4 +
            (readGraphWordAndCheckCost n + 2 + 5)) := by
      simpa [Cond.size, Expr.size] using
        Run.ite_true (d := .skip) hcond hrMarket
    simpa only [totalGraphOptionMarketProgram, Nat.add_assoc] using hrStart.seq hrBranch
  · rw [houtτ]
    exact hrStart.out_eq (by decide)

end ThresholdMarketScale
end FairDivision.FE.Hardness
