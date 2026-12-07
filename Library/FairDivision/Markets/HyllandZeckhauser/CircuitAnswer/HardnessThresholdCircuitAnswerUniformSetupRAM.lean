import FairDivision.Markets.HyllandZeckhauser.CircuitAnswer.HardnessThresholdCircuitAnswerUniformMetadataRAM
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZThresholdConstantsRAM
import Lax808846Proofs.Lib.Fill
import Lax109476Proofs.RamScalarFrame

/-!
# Fixed storage and constants setup for the circuit-answer machine

Both dimensions are numeric registers read by the preceding fixed
metadata command. The denominator fill is a counted IMP+ loop over the
register value, and the two rational constants are literal words.
Thus this setup command is one fixed program for every source circuit.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitAnswerUniformSetupRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax808846Proofs.Reasoning.Lib
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open LiteralBitEmitterRAM

/-- Fill canonical-zero denominators using the runtime coordinate
count, then write the two fixed rational threshold registers. -/
def initializeUniformCircuitAnswerStorage : Com :=
  .seq
    (.seq (.assign "circuit.coord.init.i" (.lit 0))
      (.while
        (.lt (.var "circuit.coord.init.i")
          (.var "circuit.coord.count"))
        (Fill.put "circuit.coord.d"
          "circuit.coord.init.i" (.lit 1))))
    (.seq
      (ThresholdMarketScale.writeRationalConstant
        "threshold.kappa" thresholdTolerance)
      (ThresholdMarketScale.writeRationalConstant
        "threshold.upper"
        ((1 : ℚ) - thresholdTolerance)))

/-- Exact dynamic-memory setup. The value of `N` is read from the
machine state; it does not occur in the command syntax. -/
theorem initializeUniformCircuitAnswerStorage_spec
    (B n N : ℕ) (bits : List Bool)
    (hB : 1 < B) (hN : N < B)
    (hκN : thresholdTolerance.num.natAbs < B)
    (hκD : thresholdTolerance.den < B)
    (hupperN :
      (((1 : ℚ) - thresholdTolerance).num.natAbs) < B)
    (hupperD :
      ((1 : ℚ) - thresholdTolerance).den < B) :
    Spec B
      (fun σ =>
        σ.arrs "circuit.coord.s" =
          List.replicate N 0 ∧
        σ.arrs "circuit.coord.n" =
          List.replicate N 0 ∧
        σ.arrs "circuit.coord.d" =
          List.replicate N 0 ∧
        σ.vars "circuit.coord.count" = N ∧
        σ.vars "circuit.count" = n ∧
        σ.inp = bitWords bits ∧
        σ.vars "input.remaining" =
          (bitWords bits).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      initializeUniformCircuitAnswerStorage
      (fun σ τ =>
        Represents "circuit.coord"
          (List.replicate N 0) τ ∧
        τ.vars "circuit.coord.count" = N ∧
        τ.vars "circuit.count" = n ∧
        Value "threshold.kappa"
          thresholdTolerance τ ∧
        Value "threshold.upper"
          (1 - thresholdTolerance) τ ∧
        τ.inp = bitWords bits ∧
        τ.vars "input.remaining" =
          (bitWords bits).length ∧
        τ.vars "input.valid" = 1 ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (11 * N + 18) := by
  intro σ ⟨hs, hn, hd, hcoordCount,
    hcount, hinp, hremaining, hvalid,
    hbounded⟩
  have hfillSpec :=
    Fill.loop_spec B N "circuit.coord.d"
      "circuit.coord.init.i"
      "circuit.coord.count"
      (.lit 1) (fun _ => 1)
      (by decide) hN
      (by
        intro ρ _ _ _
        exact evalB_lit (B := B) (σ := ρ) hB)
  obtain ⟨υ, hfill, hfilled, _⟩ :=
    hfillSpec σ
      ⟨⟨fun _ => 0,
        by simpa [replicate_eq_arrOf] using hd⟩,
        hcoordCount⟩
  obtain ⟨g, harray, hg⟩ := hfilled
  have hdυ : υ.arrs "circuit.coord.d" =
      List.replicate N 1 := by
    calc
      υ.arrs "circuit.coord.d" = arrOf N g := harray
      _ = arrOf N (fun _ => 1) :=
        arrOf_congr (fun i hi => hg i hi)
      _ = List.replicate N 1 :=
        (replicate_eq_arrOf N 1).symm
  have hsυ : υ.arrs "circuit.coord.s" =
      List.replicate N 0 := by
    rw [hfill.frame_arr "circuit.coord.s" (by decide)]
    exact hs
  have hnυ : υ.arrs "circuit.coord.n" =
      List.replicate N 0 := by
    rw [hfill.frame_arr "circuit.coord.n" (by decide)]
    exact hn
  have hrepυ : Represents "circuit.coord"
      (List.replicate N 0) υ := by
    simpa [Represents, rationalSign] using
      (show υ.arrs "circuit.coord.s" =
          List.replicate N 0 ∧
        υ.arrs "circuit.coord.n" =
          List.replicate N 0 ∧
        υ.arrs "circuit.coord.d" =
          List.replicate N 1 from
        ⟨hsυ, hnυ, hdυ⟩)
  have hcoordCountυ :
      υ.vars "circuit.coord.count" = N := by
    rw [hfill.frame_var "circuit.coord.count"
      (by decide)]
    exact hcoordCount
  have hcountυ : υ.vars "circuit.count" = n := by
    rw [hfill.frame_var "circuit.count"
      (by decide)]
    exact hcount
  have hinpυ : υ.inp = bitWords bits := by
    rw [hfill.frame_inp (by decide)]
    exact hinp
  have hremainingυ : υ.vars "input.remaining" =
      (bitWords bits).length := by
    rw [hfill.frame_var "input.remaining"
      (by decide)]
    exact hremaining
  have hvalidυ : υ.vars "input.valid" = 1 := by
    rw [hfill.frame_var "input.valid" (by decide)]
    exact hvalid
  have hboundedυ : υ.InpBounded B :=
    hfill.inpBounded hbounded
  obtain ⟨θ, hκRun, hκθ, _, _⟩ :=
    ThresholdMarketScale.writeRationalConstant_spec
      B "threshold.kappa" thresholdTolerance
      hB hκN hκD
      (by decide) (by decide) (by decide)
      υ trivial
  obtain ⟨τ, hupperRun, hupperτ, _, _⟩ :=
    ThresholdMarketScale.writeRationalConstant_spec
      B "threshold.upper"
      (1 - thresholdTolerance)
      hB hupperN hupperD
      (by decide) (by decide) (by decide)
      θ trivial
  have hphase : Run B
      (.seq
        (ThresholdMarketScale.writeRationalConstant
          "threshold.kappa" thresholdTolerance)
        (ThresholdMarketScale.writeRationalConstant
          "threshold.upper"
          (1 - thresholdTolerance)))
      υ τ 12 := by
    exact hκRun.seq hupperRun
  have hrepτ : Represents "circuit.coord"
      (List.replicate N 0) τ := by
    rcases hrepυ with ⟨hσ, hν, hδ⟩
    exact ⟨(hphase.frame_arr "circuit.coord.s" (by decide)).trans hσ,
      (hphase.frame_arr "circuit.coord.n" (by decide)).trans hν,
      (hphase.frame_arr "circuit.coord.d" (by decide)).trans hδ⟩
  have hcoordCountτ :
      τ.vars "circuit.coord.count" = N := by
    rw [hphase.frame_var "circuit.coord.count"
      (by decide)]
    exact hcoordCountυ
  have hcountτ : τ.vars "circuit.count" = n := by
    rw [hphase.frame_var "circuit.count"
      (by decide)]
    exact hcountυ
  have hκτ : Value "threshold.kappa"
      thresholdTolerance τ :=
    Lax109476Proofs.RamScalarFrame.value_frame
      hupperRun "threshold.kappa"
      thresholdTolerance hκθ
      (by decide) (by decide) (by decide)
  have hinpτ : τ.inp = bitWords bits := by
    rw [hphase.frame_inp (by decide)]
    exact hinpυ
  have hremainingτ : τ.vars "input.remaining" =
      (bitWords bits).length := by
    rw [hphase.frame_var "input.remaining"
      (by decide)]
    exact hremainingυ
  have hvalidτ : τ.vars "input.valid" = 1 := by
    rw [hphase.frame_var "input.valid" (by decide)]
    exact hvalidυ
  have hboundedτ : τ.InpBounded B :=
    hphase.inpBounded hboundedυ
  have houtτ : τ.out = σ.out := by
    rw [hphase.out_eq (by decide),
      hfill.out_eq (by decide)]
  refine ⟨τ, ?_, hrepτ, hcoordCountτ,
    hcountτ, hκτ, hupperτ,
    hinpτ, hremainingτ, hvalidτ,
    hboundedτ, houtτ⟩
  simpa [initializeUniformCircuitAnswerStorage]
    using hfill.seq hphase

end CircuitAnswerUniformSetupRAM
end FairDivision.FE.Hardness
