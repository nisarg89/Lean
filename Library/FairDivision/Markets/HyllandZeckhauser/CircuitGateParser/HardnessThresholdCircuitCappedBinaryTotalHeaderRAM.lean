import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitCappedBinaryTotalRAM
import FairDivision.Markets.HyllandZeckhauser.Market.GraphInput.HardnessMarketBinaryGraphHeaderRAM
import Mathlib.Tactic

/-!
# Total fixed binary-header command on full Boolean bodies

The finalizer runs only after the capped scan succeeds. A body that
exceeds the cap is rejected with the validity flag at zero, so no
large arithmetic is attempted in the finalizer. Source staged without
elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitCappedBinaryTotalHeaderRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitCappedBinaryLoopRAM
open CircuitCappedBinaryTotalRAM
open GraphBinaryHeaderRAM GraphBinaryHeaderLoopRAM
open HZBinaryTrackUpdateRAM HZBinaryTrackFinishRAM
open LiteralBitEmitterRAM

/-- The binary value always remains below its next place. -/
theorem fold_binaryScanStep_value_lt_place
    (st : BinaryScanState) (bits : List Bool)
    (h : st.value < st.place) :
    (bits.foldl binaryScanStep st).value <
      (bits.foldl binaryScanStep st).place := by
  induction bits generalizing st with
  | nil => simpa using h
  | cons b rest ih =>
      simpa [List.foldl_cons] using
        (ih (binaryScanStep st b)
          (binaryScanStep_value_lt_place st b h))

def readTotalCappedBinaryHeader : Com :=
  .seq initializeBinaryHeader
    (.seq readCappedBinaryHeaderLoop
      (.ite (.eq (.var "input.valid") (.lit 1))
        (finishTrack "graph.header")
        .skip))

/-- A full Boolean body is either decoded exactly or rejected at the
cap. The fixed command always terminates within a linear allowance. -/
theorem readTotalCappedBinaryHeader_boolean
    (B cap : ℕ) (bits : List Bool)
    (tail : List ℕ)
    (hB : 2 < B)
    (hcapPos : 0 < cap)
    (hwidth : 4 * cap < B)
    (hinput :
      (bitWords bits ++ tail).length < B) :
    Spec B
      (fun σ =>
        σ.vars "graph.header.len" = bits.length ∧
        σ.vars "input.cap" = cap ∧
        σ.inp = bitWords bits ++ tail ∧
        σ.vars "input.remaining" =
          (bitWords bits ++ tail).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      readTotalCappedBinaryHeader
      (fun σ τ =>
        τ.vars "graph.header.i" = bits.length ∧
        τ.vars "graph.header.len" = bits.length ∧
        τ.vars "input.cap" = cap ∧
        ((τ.vars "input.valid" = 1 ∧
            τ.vars "graph.header.decoded" =
              Computability.decodeNat bits ∧
            τ.vars "graph.header.decoded" < B ∧
            τ.vars "graph.header.decoded" <
              4 * cap ∧
            τ.inp = tail ∧
            τ.vars "input.remaining" =
              tail.length) ∨
          (τ.vars "input.valid" = 0 ∧
            τ.vars "input.remaining" =
              τ.inp.length ∧
            τ.inp.length ≤
              (bitWords bits ++ tail).length)) ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (100 * bits.length + 100) := by
  intro σ ⟨hlen, hcap, hin,
    hremaining, hvalid, hbounded⟩
  obtain ⟨υ, hrInit, hiυ, htrackυ,
    hlenυ, hinυ, houtυ⟩ :=
    initializeBinaryHeader_spec B
      (by omega) σ trivial
  have hcapυ : υ.vars "input.cap" = cap := by
    rw [hrInit.frame_var "input.cap"
      (by decide)]
    exact hcap
  have hremainingυ :
      υ.vars "input.remaining" =
        (bitWords bits ++ tail).length := by
    rw [hrInit.frame_var "input.remaining"
      (by decide)]
    exact hremaining
  have hvalidυ :
      υ.vars "input.valid" = 1 := by
    rw [hrInit.frame_var "input.valid"
      (by decide)]
    exact hvalid
  have hboundedυ : υ.InpBounded B :=
    hrInit.inpBounded hbounded
  obtain ⟨θ, hrLoop, hiθ, hlenθ,
    hcapθ, hresultθ, hboundedθ,
    houtθ⟩ :=
    readCappedBinaryHeaderLoop_boolean_total
      B 0 cap ⟨0, 1, false, false⟩
      bits tail υ hB hwidth
      (by
        simp [bitWords] at hinput
        omega)
      hinput (by decide)
      (by change 1 < B; omega)
      (by change 1 ≤ 2 * cap; omega)
      hiυ
      (by simpa using hlenυ.trans hlen)
      hcapυ htrackυ
      (by simpa [hinυ] using hin)
      hremainingυ hvalidυ hboundedυ
  rcases hresultθ with hgood | hbad
  · rcases hgood with
      ⟨hvalidθ, htrackθ,
        hinθ, hremainingθ,
        hplaceCapθ⟩
    have hcond :
        (Cond.eq (.var "input.valid")
          (.lit 1)).evalB B θ =
            some true := by
      simpa [hvalidθ] using
        (evalB_condEq
          (evalB_var (B := B) (σ := θ)
            (x := "input.valid")
            (by simpa only [hvalidθ]
              using (show 1 < B by omega)))
          (evalB_lit
            (by omega : 1 < B)))
    have htrackθ' :
        RepresentsTrack "graph.header"
          (binaryScanState bits) θ := by
      simpa [binaryScanState] using
        htrackθ
    have hvalueLt :
        (binaryScanState bits).value <
          (binaryScanState bits).place := by
      simpa [binaryScanState] using
        (fold_binaryScanStep_value_lt_place
          ⟨0, 1, false, false⟩ bits
          (by decide))
    have hfinalFit :
        (binaryScanState bits).value +
          (binaryScanState bits).place < B := by
      have hplace :
          (binaryScanState bits).place ≤
            2 * cap := by
        simpa [binaryScanState] using
          hplaceCapθ
      omega
    obtain ⟨τ, hrFinish, hdecoded,
      _, hinτ, houtτ⟩ :=
      (finishTrack_spec B "graph.header"
        (binaryScanState bits)
        (by omega) hfinalFit)
        θ htrackθ'
    simp only [String.reduceAppend] at hdecoded
    have hdecodedBits :
        τ.vars "graph.header.decoded" =
          Computability.decodeNat bits := by
      rw [hdecoded,
        finishedTrackArithmetic_eq,
        finishBinaryScan_eq_decodeNaturalBits,
        decodeNaturalBits_eq]
    have hdecodedBound :
        τ.vars "graph.header.decoded" < B := by
      rw [hdecoded]
      unfold finishedTrackArithmetic
      cases (binaryScanState bits).seen <;>
        cases (binaryScanState bits).lastZero <;>
        simp [bitWord] <;> omega
    have hdecodedCap :
        τ.vars "graph.header.decoded" <
          4 * cap := by
      rw [hdecoded]
      unfold finishedTrackArithmetic
      have hplace :
          (binaryScanState bits).place ≤
            2 * cap := by
        simpa [binaryScanState] using
          hplaceCapθ
      cases (binaryScanState bits).seen <;>
        cases (binaryScanState bits).lastZero <;>
        simp [bitWord] <;> omega
    have hiτ :
        τ.vars "graph.header.i" =
          bits.length := by
      rw [hrFinish.frame_var
        "graph.header.i" (by decide)]
      simpa using hiθ
    have hlenτ :
        τ.vars "graph.header.len" =
          bits.length := by
      rw [hrFinish.frame_var
        "graph.header.len" (by decide)]
      simpa using hlenθ
    have hcapτ :
        τ.vars "input.cap" = cap := by
      rw [hrFinish.frame_var
        "input.cap" (by decide)]
      exact hcapθ
    have hvalidτ :
        τ.vars "input.valid" = 1 := by
      rw [hrFinish.frame_var
        "input.valid" (by decide)]
      exact hvalidθ
    have hremainingτ :
        τ.vars "input.remaining" =
          tail.length := by
      rw [hrFinish.frame_var
        "input.remaining" (by decide)]
      exact hremainingθ
    have hrBranch : Run B
        (.ite (.eq (.var "input.valid")
            (.lit 1))
          (finishTrack "graph.header")
          .skip) θ τ 80 :=
      (Run.ite_true (d := (.skip : Com))
        hcond hrFinish).mono (by norm_num [Cond.size, Expr.size])
    refine ⟨τ, ?_, hiτ, hlenτ,
      hcapτ, Or.inl
        ⟨hvalidτ, hdecodedBits,
          hdecodedBound, hdecodedCap,
          hinτ.trans hinθ,
          hremainingτ⟩,
      hrFinish.inpBounded hboundedθ,
      ?_⟩
    · apply Run.mono (hrInit.seq (hrLoop.seq hrBranch))
      omega
    · rw [houtτ, houtθ, houtυ]
  · rcases hbad with
      ⟨hvalidθ, hremainingθ,
        hlengthθ⟩
    have hcond :
        (Cond.eq (.var "input.valid")
          (.lit 1)).evalB B θ =
            some false := by
      simpa [hvalidθ] using
        (evalB_condEq
          (evalB_var (B := B) (σ := θ)
            (x := "input.valid")
            (by simpa only [hvalidθ]
              using (show 0 < B by omega)))
          (evalB_lit
            (by omega : 1 < B)))
    have hrBranch : Run B
        (.ite (.eq (.var "input.valid")
            (.lit 1))
          (finishTrack "graph.header")
          .skip) θ θ 80 :=
      (Run.ite_false
        (c := finishTrack "graph.header")
        hcond (Run.skip (B := B) (σ := θ))).mono
          (by norm_num [Cond.size, Expr.size])
    refine ⟨θ, ?_, by simpa using hiθ,
      by simpa using hlenθ, hcapθ,
      Or.inr ⟨hvalidθ,
        hremainingθ, hlengthθ⟩,
      hboundedθ, ?_⟩
    · apply Run.mono (hrInit.seq (hrLoop.seq hrBranch))
      omega
    · exact houtθ.trans houtυ

end CircuitCappedBinaryTotalHeaderRAM
end FairDivision.FE.Hardness
