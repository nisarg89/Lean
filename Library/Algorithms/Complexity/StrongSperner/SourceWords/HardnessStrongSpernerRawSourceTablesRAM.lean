import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawSourceCountsRAM
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawDescriptorFinish
import Mathlib.Tactic

/-!
# One fixed physical reader for the StrongSperner source tables

After the unary header, this command copies the loop counts, reads
every Boolean gate record, and reads every output gate address. Its
postcondition identifies all four numeric descriptor arrays exactly.
The paper gadget and fanout descriptor construction starts from this
concrete physical representation.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerRawSourceTablesRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open StrongSpernerUnaryInputCodec
open StrongSpernerRawGateArraysRAM
open StrongSpernerRawOutputRAM
open StrongSpernerRawGateTableRAM
open StrongSpernerRawOutputTableRAM
open StrongSpernerRawSourceCountsRAM
open StrongSpernerRawDescriptorFinish

def readRawSourceTables : Com :=
  .seq setRawSourceCounts
    (.seq readAllRawGateRecords readAllRawOutputs)

theorem readRawSourceTables_spec
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (tail : List ℕ)
    (hB : 8 < B)
    (hN : N < B)
    (hgates : gates < B)
    (hinputs : N * Nat.size M < B)
    (hwordB :
      (bitWords (boolGateTableBits
        (N * Nat.size M) gates C.circuit.gate) ++
       bitWords (boolOutputBits N gates C.circuit.output) ++
       tail).length < B) :
    Spec B
      (fun σ =>
        σ.vars "source.N" = N ∧
        σ.vars "source.gates" = gates ∧
        RawGatePrefixes C 0 σ ∧
        RawOutputPrefix C 0 σ ∧
        σ.inp =
          bitWords (boolGateTableBits
            (N * Nat.size M) gates C.circuit.gate) ++
          bitWords (boolOutputBits N gates C.circuit.output) ++
          tail ∧
        σ.vars "input.remaining" = σ.inp.length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      readRawSourceTables
      (fun σ τ =>
        RawSourceDescriptorArrays C τ ∧
        τ.inp = tail ∧
        τ.vars "input.remaining" = tail.length ∧
        τ.vars "input.valid" = 1 ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (4 +
        ((500 * ((boolGateTableBits
          (N * Nat.size M) gates C.circuit.gate).length
          + 1) + 108) * gates + 6) +
        ((100 * (gates + 1) + 23) * N + 6)) := by
  intro σ ⟨hn, hg, hgatePrefix,
    houtputPrefix, hin, hremaining,
    hvalid, hbounded⟩
  obtain ⟨υ, hrCounts, hgateCountυ,
    houtputCountυ, hnυ, hgυ, hinυ,
    houtυ, harrυ⟩ :=
    (setRawSourceCounts_spec B N gates hN hgates)
      σ ⟨hn, hg⟩
  have hgatePrefixυ : RawGatePrefixes C 0 υ := by
    simpa [RawGatePrefixes, harrυ] using hgatePrefix
  have houtputPrefixυ : RawOutputPrefix C 0 υ := by
    simpa [RawOutputPrefix, harrυ] using houtputPrefix
  have hremainingυ : υ.vars "input.remaining" =
      υ.inp.length := by
    rw [hrCounts.frame_var "input.remaining"
      (by decide), hinυ]
    exact hremaining
  have hvalidυ : υ.vars "input.valid" = 1 := by
    rw [hrCounts.frame_var "input.valid" (by decide)]
    exact hvalid
  have hboundedυ : υ.InpBounded B :=
    hrCounts.inpBounded hbounded
  have hgateWordB :
      (bitWords (boolGateTableBits
        (N * Nat.size M) gates C.circuit.gate) ++
        (bitWords (boolOutputBits N gates
          C.circuit.output) ++ tail)).length < B := by
    simpa [List.append_assoc] using hwordB
  obtain ⟨θ, hrGate, hcursorGate,
    hgatePrefixθ, hinθ, hremainingθ,
    hvalidθ, hboundedθ, houtθ⟩ :=
    (readAllRawGateRecords_spec C
      (bitWords (boolOutputBits N gates
        C.circuit.output) ++ tail)
      hB hinputs hgates hgateWordB) υ
      ⟨hgateCountυ, hgatePrefixυ,
        by simpa [List.append_assoc] using
          hinυ.trans hin,
        by simpa [hinυ] using hremainingυ,
        hvalidυ, hboundedυ⟩
  have houtputCountθ :
      θ.vars "source.output.count" = N := by
    rw [hrGate.frame_var "source.output.count"
      (by decide)]
    exact houtputCountυ
  have houtputPrefixθ : RawOutputPrefix C 0 θ := by
    have harr : θ.arrs "raw.output" =
        υ.arrs "raw.output" :=
      hrGate.frame_arr "raw.output" (by decide)
    simpa [RawOutputPrefix, harr] using
      houtputPrefixυ
  have houtputWordB :
      (bitWords (boolOutputBits N gates
        C.circuit.output) ++ tail).length < B := by
    have h := hgateWordB
    simp only [List.length_append] at h ⊢
    omega
  obtain ⟨τ, hrOutput, hcursorOutput,
    houtputPrefixτ, hinτ, hremainingτ,
    hvalidτ, hboundedτ, houtOutputτ⟩ :=
    (readAllRawOutputs_spec C tail
      (by omega) hN hgates houtputWordB) θ
      ⟨houtputCountθ, houtputPrefixθ,
        hinθ, by simpa [hinθ] using hremainingθ,
        hvalidθ, hboundedθ⟩
  have hgatePrefixτ : RawGatePrefixes C gates τ := by
    have hk : τ.arrs "raw.kind" =
        θ.arrs "raw.kind" :=
      hrOutput.frame_arr "raw.kind" (by decide)
    have ha0 : τ.arrs "raw.arg0" =
        θ.arrs "raw.arg0" :=
      hrOutput.frame_arr "raw.arg0" (by decide)
    have ha1 : τ.arrs "raw.arg1" =
        θ.arrs "raw.arg1" :=
      hrOutput.frame_arr "raw.arg1" (by decide)
    simpa [RawGatePrefixes, hk, ha0, ha1]
      using hgatePrefixθ
  have harrays : RawSourceDescriptorArrays C τ :=
    rawSourceDescriptorArrays_of_finished_prefixes
      C τ hgatePrefixτ houtputPrefixτ
  refine ⟨τ, ?_, harrays, hinτ,
    hremainingτ, hvalidτ, hboundedτ, ?_⟩
  · simpa [readRawSourceTables,Nat.add_assoc] using
      hrCounts.seq (hrGate.seq hrOutput)
  · rw [houtOutputτ, houtθ, houtυ]

end StrongSpernerRawSourceTablesRAM
end FairDivision.FE.Hardness
