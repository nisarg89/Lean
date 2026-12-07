import FairDivision.Markets.HyllandZeckhauser.CircuitAnswer.HardnessThresholdCircuitAnswerInitRAM
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZThresholdConstantsRAM
import Lax109476Proofs.RamScalarFrame

/-!
# Complete physical setup for the circuit-answer decoder

Starting from zeroed coordinate arrays and a length-prefixed threshold
answer tape, this program fills canonical zero denominators, initializes
the safe input reader, writes the two fixed rational thresholds, and
sets the original-wire count. Its postcondition is exactly the initial
state required by the all-word circuit-answer machine.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitAnswerSetupRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open LiteralBitEmitterRAM CircuitAnswerInitRAM

/-- The four setup phases before the total guarded parser and writer. -/
def initializeCircuitAnswerDecoder
    (n gates : ℕ) : Com :=
  .seq (initializeCoordinatesAndInput (n + gates * 4))
    (.seq (ThresholdMarketScale.writeRationalConstant
      "threshold.kappa" thresholdTolerance)
      (.seq (ThresholdMarketScale.writeRationalConstant
        "threshold.upper" ((1 : ℚ) - thresholdTolerance))
        (.assign "circuit.count" (.lit n))))

/-- Exact setup from zeroed memory and the public physical input tape. -/
theorem initializeCircuitAnswerDecoder_spec
    (B n gates : ℕ) (bits : List Bool)
    (hB : 1 < B)
    (hN : n + gates * 4 < B)
    (hκN : thresholdTolerance.num.natAbs < B)
    (hκD : thresholdTolerance.den < B)
    (hupperN : (((1 : ℚ) - thresholdTolerance).num.natAbs) < B)
    (hupperD : ((1 : ℚ) - thresholdTolerance).den < B) :
    Spec B
      (fun σ =>
        σ.arrs "circuit.coord.s" =
          List.replicate (n + gates * 4) 0 ∧
        σ.arrs "circuit.coord.n" =
          List.replicate (n + gates * 4) 0 ∧
        σ.arrs "circuit.coord.d" =
          List.replicate (n + gates * 4) 0 ∧
        σ.inp = bits.length :: bitWords bits ∧
        σ.InpBounded B)
      (initializeCircuitAnswerDecoder n gates)
      (fun σ τ =>
        Represents "circuit.coord"
          (List.replicate (n + gates * 4) 0) τ ∧
        τ.vars "circuit.coord.count" = n + gates * 4 ∧
        Value "threshold.kappa" thresholdTolerance τ ∧
        Value "threshold.upper" (1 - thresholdTolerance) τ ∧
        τ.vars "circuit.count" = n ∧
        τ.inp = bitWords bits ∧
        τ.vars "input.remaining" =
          (bitWords bits).length ∧
        τ.vars "input.valid" = 1 ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (11 * (n + gates * 4) + 25) := by
  intro σ hpre
  obtain ⟨υ, hinit, hrepυ, hcoordCountυ,
    hinpυ, hremainingυ, hvalidυ,
    hboundedυ, houtυ⟩ :=
    initializeCoordinatesAndInput_spec
      B (n + gates * 4) bits hB hN σ hpre
  obtain ⟨θ, hκRun, hκθ, _, _⟩ :=
    ThresholdMarketScale.writeRationalConstant_spec
      B "threshold.kappa" thresholdTolerance
      hB hκN hκD (by decide) (by decide)
      (by decide) υ trivial
  obtain ⟨ρ, hupperRun, hupperρ, _, _⟩ :=
    ThresholdMarketScale.writeRationalConstant_spec
      B "threshold.upper" (1 - thresholdTolerance)
      hB hupperN hupperD (by decide)
      (by decide) (by decide) θ trivial
  have hnB : n < B := by omega
  let τ := ρ.setVar "circuit.count" n
  have hcountRun : Run B
      (.assign "circuit.count" (.lit n)) ρ τ 2 := by
    simpa [τ] using
      (Run.assign (evalB_lit (B := B) (σ := ρ) hnB))
  have hphase : Run B
      (.seq (ThresholdMarketScale.writeRationalConstant
        "threshold.kappa" thresholdTolerance)
        (.seq (ThresholdMarketScale.writeRationalConstant
          "threshold.upper" (1 - thresholdTolerance))
          (.assign "circuit.count" (.lit n))))
      υ τ 14 := by
    exact hκRun.seq (hupperRun.seq hcountRun)
  have hrepτ : Represents "circuit.coord"
      (List.replicate (n + gates * 4) 0) τ := by
    rcases hrepυ with ⟨hs, hn, hd⟩
    exact ⟨(hphase.frame_arr "circuit.coord.s"
        (by simp [ThresholdMarketScale.writeRationalConstant, Com.warrs])).trans hs,
      (hphase.frame_arr "circuit.coord.n"
        (by simp [ThresholdMarketScale.writeRationalConstant, Com.warrs])).trans hn,
      (hphase.frame_arr "circuit.coord.d"
        (by simp [ThresholdMarketScale.writeRationalConstant, Com.warrs])).trans hd⟩
  have hcoordCountτ : τ.vars "circuit.coord.count" =
      n + gates * 4 := by
    rw [hphase.frame_var "circuit.coord.count"
      (by simp [ThresholdMarketScale.writeRationalConstant, Com.wvars] <;> decide)]
    exact hcoordCountυ
  have hκρ : Value "threshold.kappa"
      thresholdTolerance ρ :=
    Lax109476Proofs.RamScalarFrame.value_frame
      hupperRun "threshold.kappa" thresholdTolerance
      hκθ (by decide) (by decide) (by decide)
  have hκτ : Value "threshold.kappa"
      thresholdTolerance τ :=
    Lax109476Proofs.RamScalarFrame.value_frame
      hcountRun "threshold.kappa" thresholdTolerance
      hκρ (by simp [Com.wvars] <;> decide)
      (by simp [Com.wvars] <;> decide) (by simp [Com.wvars] <;> decide)
  have hupperτ : Value "threshold.upper"
      (1 - thresholdTolerance) τ :=
    Lax109476Proofs.RamScalarFrame.value_frame
      hcountRun "threshold.upper" (1 - thresholdTolerance)
      hupperρ (by simp [Com.wvars] <;> decide)
      (by simp [Com.wvars] <;> decide) (by simp [Com.wvars] <;> decide)
  have hcountτ : τ.vars "circuit.count" = n := by
    simp [τ]
  have hinpτ : τ.inp = bitWords bits := by
    rw [hphase.frame_inp (by simp [ThresholdMarketScale.writeRationalConstant, Com.reads])]
    exact hinpυ
  have hremainingτ : τ.vars "input.remaining" =
      (bitWords bits).length := by
    rw [hphase.frame_var "input.remaining"
      (by simp [ThresholdMarketScale.writeRationalConstant, Com.wvars] <;> decide)]
    exact hremainingυ
  have hvalidτ : τ.vars "input.valid" = 1 := by
    rw [hphase.frame_var "input.valid"
      (by simp [ThresholdMarketScale.writeRationalConstant, Com.wvars] <;> decide)]
    exact hvalidυ
  have hboundedτ : τ.InpBounded B :=
    hphase.inpBounded hboundedυ
  have houtτ : τ.out = σ.out := by
    rw [hphase.out_eq (by simp [ThresholdMarketScale.writeRationalConstant, Com.NoWrite]), houtυ]
  refine ⟨τ, ?_, hrepτ, hcoordCountτ,
    hκτ, hupperτ, hcountτ, hinpτ,
    hremainingτ, hvalidτ, hboundedτ, houtτ⟩
  simpa [initializeCircuitAnswerDecoder,
    Nat.add_assoc] using hinit.seq hphase

end CircuitAnswerSetupRAM
end FairDivision.FE.Hardness
