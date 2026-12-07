import Mathlib.Data.List.GetD
import FairDivision.Markets.HyllandZeckhauser.CircuitAnswer.HardnessThresholdCircuitAnswerTraceSemantics
import FairDivision.Markets.HyllandZeckhauser.Encoding.Trace.HardnessHZAnswerGuardRAM
import FairDivision.Markets.HyllandZeckhauser.Encoding.Trace.HardnessHZAnswerToThresholdRAM
import Lax109476Proofs.RamScalarFrame

/-!
# Total physical threshold-to-Pure-Circuit answer decoder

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
namespace CircuitAnswerTotalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RationalArithmeticBounds
open LiteralBitEmitterRAM HZEntryTrace HZPriceTableRAM
open HZAnswerGuardRAM CircuitAnswerGuardedParserRAM
open CircuitAnswerTraceSemantics CircuitAnswerTraceHeight
open CircuitVertexLoopRAM

/-- The total source-circuit answer decoder: validated coordinate parse,
then an output guard around the complete original-wire loop. -/
def totalCircuitAnswerRAM (n gates : ℕ) : Com :=
  .seq (guardedReadThresholdCoordinates (n + gates * 4))
    (guardedAnswerOutput emitAllOriginalWires)

private theorem coordinateReader_var_frame
    (name : String)
    (hindex : name ≠ "vec.i")
    (hread : name ∉ HZTaggedSymbolInputRAM.readRationalEntrySymbols.wvars)
    (hstore : name ∉
      (HZGuardedPriceEntryRAM.finishAndStorePrice "circuit.coord").wvars)
    (N : ℕ) : name ∉ (guardedReadThresholdCoordinates N).wvars := by
  have framePrices (count start : ℕ) :
      name ∉ (HZGuardedPricesRAM.guardedReadPrices "circuit.coord" start count).wvars := by
    induction count generalizing start with
    | zero => simp [HZGuardedPricesRAM.guardedReadPrices]
    | succ count ih =>
        simp [HZGuardedPricesRAM.guardedReadPrices, Com.wvars,
          hindex, hread, hstore, ih]
  exact framePrices N 0

/-- Exact all-word output semantics and a linear instruction allowance.
This is an IMP+ machine theorem; it does not assert a `GameTheory.FPn`
field or uniform program-size bound for the count-unrolled reader. -/
theorem totalCircuitAnswerRAM_spec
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
        Value "threshold.kappa" thresholdTolerance σ ∧
        Value "threshold.upper" (1 - thresholdTolerance) σ ∧
        σ.vars "circuit.count" = n ∧
        σ.inp = bitWords bits ∧
        σ.vars "input.remaining" =
          (bitWords bits).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      (totalCircuitAnswerRAM n gates)
      (fun σ τ =>
        τ.out = σ.out ++ bitWords
          (thresholdToPureCircuitAnswerWord
            (pureCircuitBits C, bits)))
      ((200 * bits.length + 300 * (n + gates * 4) + 5) +
        (161 * n + 26)) := by
  let N := n + gates * 4
  have hsmall : 1 < B := by nlinarith
  have hrecordSpec :=
    guardedReadThresholdCoordinates_spec
      B N bits hparserB hN
  intro σ ⟨hrepσ, hκσ, hupperσ, hcountσ,
    hinpσ, hremainingσ, hvalidσ, hboundedσ⟩
  obtain ⟨υ, hrecord, hrecordResult, houtυ⟩ :=
    hrecordSpec σ ⟨hrepσ, hinpσ,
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
      · simpa [totalCircuitAnswerRAM, N] using
          (hrecord.seq hguard).mono (by omega)
      · simpa [hdefault, bitWords] using houtτ.trans houtυ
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
          · simpa [totalCircuitAnswerRAM, N] using
              (hrecord.seq hguard).mono (by omega)
          · simpa [hdefault, bitWords] using houtτ.trans houtυ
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
          have frameReader (name : String)
              (hindex : name ≠ "vec.i")
              (hread : name ∉ HZTaggedSymbolInputRAM.readRationalEntrySymbols.wvars)
              (hstore : name ∉
                (HZGuardedPriceEntryRAM.finishAndStorePrice "circuit.coord").wvars) :
              name ∉ (guardedReadThresholdCoordinates N).wvars :=
            coordinateReader_var_frame name hindex hread hstore N
          have hκυ : Value "threshold.kappa"
              thresholdTolerance υ :=
            Lax109476Proofs.RamScalarFrame.value_frame
              hrecord "threshold.kappa" thresholdTolerance
              hκσ (frameReader _ (by decide) (by decide) (by decide))
              (frameReader _ (by decide) (by decide) (by decide))
              (frameReader _ (by decide) (by decide) (by decide))
          have hupperυ : Value "threshold.upper"
              (1 - thresholdTolerance) υ :=
            Lax109476Proofs.RamScalarFrame.value_frame
              hrecord "threshold.upper"
              (1 - thresholdTolerance) hupperσ
              (frameReader _ (by decide) (by decide) (by decide))
              (frameReader _ (by decide) (by decide) (by decide))
              (frameReader _ (by decide) (by decide) (by decide))
          have hcountυ : υ.vars "circuit.count" = n := by
            exact (hrecord.frame_var "circuit.count"
              (frameReader _ (by decide) (by decide) (by decide))).trans hcountσ
          have hz : ∀ i : Fin N, Height (z i) M := by
            intro i
            have hi : i.val < decoded.length := by
              simp [hdecodedLen]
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
          · simpa [totalCircuitAnswerRAM, N] using
              (hrecord.seq hguard).mono (by omega)
          · simpa only [houtυ, hmap] using houtτ

end CircuitAnswerTotalRAM
end FairDivision.FE.Hardness
