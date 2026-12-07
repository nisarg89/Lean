import Mathlib.Data.List.GetD
import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitUniformCoordinateRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitAnswer.HardnessThresholdCircuitAnswerTraceSemantics
import FairDivision.Markets.HyllandZeckhauser.Encoding.Trace.HardnessHZAnswerGuardRAM
import FairDivision.Markets.HyllandZeckhauser.Encoding.Trace.HardnessHZAnswerToThresholdRAM

/-!
# Uniform-program threshold-to-Pure-Circuit answer decoder

The guarded rational reader and guarded original-wire writer form a
total Boolean-word machine for a canonical source circuit. A malformed
entry or trailing suffix emits the empty default word. A complete
record emits exactly the public Pure-Circuit assignment word, including
noncanonical but parseable rational encodings. The common word bound and
rational height are explicit parameters; a separate source must turn
this IMP+ family into the pinned Boolean-machine `FPn` interface.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitAnswerUniformTotalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RationalArithmeticBounds
open LiteralBitEmitterRAM HZEntryTrace HZPriceTableRAM
open HZAnswerGuardRAM CircuitUniformCoordinateRAM
open CircuitAnswerTraceSemantics CircuitAnswerTraceHeight
open CircuitVertexLoopRAM

/-- One fixed source-circuit answer decoder for every coordinate count:
validated dynamic coordinate scan, then the output guard and original-wire
classifier. No circuit size is baked into the command syntax. -/
def uniformTotalCircuitAnswerRAM : Com :=
  .seq uniformGuardedThresholdCoordinates
    (guardedAnswerOutput emitAllOriginalWires)

/-- Exact all-word output semantics and a linear instruction allowance.
This is an IMP+ machine theorem for one fixed program; a separate
RAM-polytime and TM2 transfer is still required for `FPn`. -/
theorem uniformTotalCircuitAnswerRAM_spec
    {n gates : ℕ} (C : PureCircuit n gates)
    (B M : ℕ) (bits : List Bool)
    (hparserB : 2 ^ (bits.length + 1) < B)
    (hM : 2 ^ (bits.length + 1) ≤ M)
    (hN : n + gates * 4 < B)
    (hB : 2 * M ^ 2 + 3 < B)
    (hκ : Height thresholdTolerance M)
    (hupper : Height ((1 : ℚ) - thresholdTolerance) M) :
    Spec B
      (fun σ =>
        Represents "circuit.coord"
          (List.replicate (n + gates * 4) 0) σ ∧
        σ.vars "circuit.coord.count" = n + gates * 4 ∧
        Value "threshold.kappa" thresholdTolerance σ ∧
        Value "threshold.upper" (1 - thresholdTolerance) σ ∧
        σ.vars "circuit.count" = n ∧
        σ.inp = bitWords bits ∧
        σ.vars "input.remaining" =
          (bitWords bits).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      uniformTotalCircuitAnswerRAM
      (fun σ τ =>
        τ.out = σ.out ++ bitWords
          (thresholdToPureCircuitAnswerWord
            (pureCircuitBits C, bits)))
      ((250 * bits.length + 300 * (n + gates * 4) + 12) +
        (161 * n + 26)) := by
  let N := n + gates * 4
  have hsmall : 1 < B := by nlinarith
  have hrecordSpec :=
    uniformGuardedThresholdCoordinates_spec
      B N bits hparserB hN
  intro σ ⟨hrepσ, hcoordCountσ,
    hκσ, hupperσ, hcountσ,
    hinpσ, hremainingσ, hvalidσ, hboundedσ⟩
  obtain ⟨υ, hrecord, hrecordResult, houtυ⟩ :=
    hrecordSpec σ ⟨hrepσ, hcoordCountσ,
      hinpσ,
      hremainingσ, hvalidσ, hboundedσ⟩
  cases htrace : decodeEntryTrace N bits with
  | none =>
      have hcase :
          υ.inp = [] ∧
          υ.vars "input.remaining" = 0 ∧
          υ.vars "input.valid" = 0 := by
        simpa [htrace] using hrecordResult
      have hbad : υ.vars "input.valid" = 0 ∨
          (υ.vars "input.valid" = 1 ∧
            0 < υ.vars "input.remaining" ∧
            υ.vars "input.remaining" < B) := by
        exact Or.inl hcase.2.2
      obtain ⟨τ, hguard, houtτ⟩ :=
        guardedAnswerOutput_reject_spec
          B emitAllOriginalWires hsmall υ hbad
      have hdefault :=
        circuitAnswer_empty_of_trace_none C bits htrace
      refine ⟨τ, ?_, ?_⟩
      · simpa [uniformTotalCircuitAnswerRAM, N] using
          (hrecord.seq hguard).mono (by omega)
      · simp [houtτ, houtυ, hdefault, bitWords]
  | some trace =>
      have hcase :
          Represents "circuit.coord"
            (trace.symbols.map decodeRationalSymbolsDirect) υ ∧
          υ.inp = bitWords trace.rest ∧
          υ.vars "input.remaining" =
            (bitWords trace.rest).length ∧
          υ.vars "input.valid" = 1 := by
        simpa [htrace] using hrecordResult
      cases hrest : trace.rest with
      | cons b rest =>
          have hshape := decodeEntryTrace_shape
            N bits trace htrace
          have htailLen : trace.rest.length ≤ bits.length := by
            rw [hshape]
            simp [List.length_append]
          have hbitsB : bits.length < B :=
            (Nat.lt_two_pow_self (n := _)).trans
              ((Nat.pow_le_pow_right (by decide)
                (Nat.le_succ _)).trans_lt hparserB)
          have htailB :
              (bitWords trace.rest).length < B := by
            simpa [bitWords] using htailLen.trans_lt hbitsB
          have hbad : υ.vars "input.valid" = 0 ∨
              (υ.vars "input.valid" = 1 ∧
                0 < υ.vars "input.remaining" ∧
                υ.vars "input.remaining" < B) := by
            right
            refine ⟨hcase.2.2.2, ?_, ?_⟩
            · rw [hcase.2.2.1]
              simp [hrest, bitWords]
            · rw [hcase.2.2.1]
              exact htailB
          obtain ⟨τ, hguard, houtτ⟩ :=
            guardedAnswerOutput_reject_spec
              B emitAllOriginalWires hsmall υ hbad
          have hdefault :=
            circuitAnswer_empty_of_trace_tail
              C bits trace htrace (by simp [hrest])
          refine ⟨τ, ?_, ?_⟩
          · simpa [uniformTotalCircuitAnswerRAM, N] using
              (hrecord.seq hguard).mono (by omega)
          · simp [houtτ, houtυ, hdefault, bitWords]
      | nil =>
          let decoded :=
            trace.symbols.map decodeRationalSymbolsDirect
          let z : Fin N → ℚ :=
            fun v => decoded.getD v.val 0
          have hcount : trace.symbols.length = N :=
            decodeEntryTrace_count N bits trace htrace
          have hdecodedLen : decoded.length = N := by
            simpa [decoded] using hcount
          have hlist : List.ofFn z = decoded :=
            ThresholdMarketScale.ofFn_getD_eq
              decoded hdecodedLen
          have hrepυ :
              Represents "circuit.coord" (List.ofFn z) υ := by
            simpa [hlist, decoded] using hcase.1
          have hκυ : Value "threshold.kappa"
              thresholdTolerance υ :=
            Lax109476Proofs.RamScalarFrame.value_frame
              hrecord "threshold.kappa" thresholdTolerance
              hκσ (by decide) (by decide) (by decide)
          have hupperυ : Value "threshold.upper"
              (1 - thresholdTolerance) υ :=
            Lax109476Proofs.RamScalarFrame.value_frame
              hrecord "threshold.upper"
              (1 - thresholdTolerance) hupperσ
              (by decide) (by decide) (by decide)
          have hcountυ : υ.vars "circuit.count" = n := by
            rw [hrecord.frame_var "circuit.count" (by decide)]
            exact hcountσ
          have hz : ∀ i : Fin N, Height (z i) M := by
            intro i
            have hi : i.val < decoded.length := by
              simpa [hdecodedLen] using i.isLt
            have hmem : z i ∈ decoded := by
              change decoded.getD i.val 0 ∈ decoded
              rw [List.getD_eq_getElem _ _ hi]
              exact List.getElem_mem hi
            exact height_mono (z i)
              (acceptedThresholdTrace_height
                N bits trace htrace (z i) hmem) hM
          have hwriter := emitAllOriginalWires_spec
            B M z hB hN hz hκ hupper
          obtain ⟨τ, hguard, houtτ, _⟩ :=
            guardedAnswerOutput_accept_spec
              B (161 * n + 6) emitAllOriginalWires
              _ _ hsmall hwriter υ
              ⟨⟨hrepυ, hκυ, hupperυ, hcountυ⟩,
                hcase.2.2.2,
                by simpa [hrest, bitWords] using hcase.2.2.1⟩
          have hmap := circuitAnswer_of_complete_trace
            C bits trace htrace hrest
          refine ⟨τ, ?_, ?_⟩
          · simpa [uniformTotalCircuitAnswerRAM, N] using
              (hrecord.seq hguard).mono (by omega)
          · simp only [houtτ, houtυ, hmap] <;> rfl

end CircuitAnswerUniformTotalRAM
end FairDivision.FE.Hardness
