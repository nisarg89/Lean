import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawSourceTablesRAM
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryTripleRAM
import Mathlib.Tactic

/-!
# Physical parser of a complete canonical StrongSperner source word

One fixed RAM program reads the public unary dimensions and then the
Boolean-gate and output-address tables. Its result is the four exact
raw source descriptor arrays. This is the physical input boundary for
the paper feedback circuit construction.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerRawSourceRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open StrongSpernerUnaryInputCodec
open StrongSpernerUnaryTripleRAM
open StrongSpernerRawGateArraysRAM
open StrongSpernerRawOutputRAM
open StrongSpernerRawSourceTablesRAM
open StrongSpernerRawDescriptorFinish

def readStrongSpernerRawSource : Com :=
  .seq readThreeUnaryDimensions readRawSourceTables

theorem readStrongSpernerRawSource_spec
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hB : 8 < B)
    (hN : N + 1 < B)
    (hM : M + 1 < B)
    (hgates : gates + 1 < B)
    (hinputs : N * Nat.size M < B)
    (hwordB :
      (bitWords (strongSpernerCircuitBits C)).length < B) :
    Spec B
      (fun σ =>
        RawGatePrefixes C 0 σ ∧
        RawOutputPrefix C 0 σ ∧
        σ.inp = bitWords (strongSpernerCircuitBits C) ∧
        σ.vars "input.remaining" = σ.inp.length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      readStrongSpernerRawSource
      (fun σ τ =>
        RawSourceDescriptorArrays C τ ∧
        τ.vars "source.N" = N ∧
        τ.vars "source.M" = M ∧
        τ.vars "source.gates" = gates ∧
        τ.inp = [] ∧
        τ.vars "input.remaining" = 0 ∧
        τ.vars "input.valid" = 1 ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (((100 * (N + 1) + 16) +
          (100 * (M + 1) + 16) +
          (100 * (gates + 1) + 16)) +
        (4 +
          ((500 * ((boolGateTableBits
            (N * Nat.size M) gates C.circuit.gate).length
            + 1) + 108) * gates + 6) +
          ((100 * (gates + 1) + 23) * N + 6))) := by
  intro σ ⟨hgatePrefixσ, houtputPrefixσ,
    hinσ, hremainingσ, hvalidσ,
    hboundedσ⟩
  let table :=
    bitWords (boolGateTableBits
      (N * Nat.size M) gates C.circuit.gate) ++
    bitWords (boolOutputBits N gates C.circuit.output)
  have hword : σ.inp =
      bitWords (unaryNatBits N) ++
      bitWords (unaryNatBits M) ++
      bitWords (unaryNatBits gates) ++ table := by
    simpa [strongSpernerCircuitBits, bitWords,
      List.map_append, table, List.append_assoc]
      using hinσ
  have hwordLength :
      (bitWords (unaryNatBits N) ++
       bitWords (unaryNatBits M) ++
       bitWords (unaryNatBits gates) ++ table).length
        < B := by
    simpa [strongSpernerCircuitBits, bitWords,
      List.map_append, table, List.append_assoc]
      using hwordB
  obtain ⟨υ, hrHeader, hnυ, hmυ, hgυ,
    hinυ, hremainingυ, hvalidυ,
    hboundedυ, houtυ⟩ :=
    (readThreeUnaryDimensions_spec B N M gates
      table (by omega) hN hM hgates
      hwordLength) σ
      ⟨hword, by simpa [hword] using hremainingσ,
        hvalidσ, hboundedσ⟩
  have hgatePrefixυ : RawGatePrefixes C 0 υ := by
    have harr : υ.arrs = σ.arrs :=
      hrHeader.frame_arrs_eqOn (by decide)
    simpa [RawGatePrefixes, harr] using hgatePrefixσ
  have houtputPrefixυ : RawOutputPrefix C 0 υ := by
    have harr : υ.arrs = σ.arrs :=
      hrHeader.frame_arrs_eqOn (by decide)
    simpa [RawOutputPrefix, harr] using houtputPrefixσ
  have htableB : table.length < B := by
    have h := hwordLength
    simp only [List.length_append] at h
    omega
  obtain ⟨τ, hrTables, hdescriptors,
    hinτ, hremainingτ, hvalidτ,
    hboundedτ, houtTablesτ⟩ :=
    (readRawSourceTables_spec C []
      hB (by omega) (by omega)
      hinputs (by simpa [table, List.append_assoc]
        using htableB)) υ
      ⟨hnυ, hgυ, hgatePrefixυ,
        houtputPrefixυ,
        by simpa [table, List.append_assoc]
          using hinυ,
        by simpa [hinυ] using hremainingυ,
        hvalidυ, hboundedυ⟩
  have hnτ : τ.vars "source.N" = N := by
    rw [hrTables.frame_var "source.N" (by decide)]
    exact hnυ
  have hmτ : τ.vars "source.M" = M := by
    rw [hrTables.frame_var "source.M" (by decide)]
    exact hmυ
  have hgτ : τ.vars "source.gates" = gates := by
    rw [hrTables.frame_var "source.gates" (by decide)]
    exact hgυ
  refine ⟨τ, ?_, hdescriptors, hnτ, hmτ, hgτ,
    hinτ, hremainingτ,
    hvalidτ, hboundedτ, ?_⟩
  · simpa [readStrongSpernerRawSource] using
      hrHeader.seq hrTables
  · rw [houtTablesτ, houtυ]

end StrongSpernerRawSourceRAM
end FairDivision.FE.Hardness
