import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPhysicalArrayCapacities
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryInputSize
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawSourceRAM
import ArithmeticPrograms.RAM.RAMArrayLengthPreservation
import Lax109476Proofs.RamInput
import Mathlib.Tactic

/-!
# Public StrongSperner source parsing from zero memory

The physical input has the RAM convention's length cell followed by
the public Boolean source word.  One fixed command initializes the
safe reader and fills the raw gate/output banks.  All other banks
retain their initial zero contents and all capacities are preserved.

This is
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerInitialSourceRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamInput
open LiteralBitEmitterRAM
open StrongSpernerUnaryInputCodec
open StrongSpernerRawSourceRAM
open StrongSpernerRawDescriptorFinish
open StrongSpernerPhysicalArrayCapacities
open FairDivision.FE.RAMArrayLengthPreservation

def initializeAndReadStrongSpernerSource : Com :=
  .seq startInput readStrongSpernerRawSource

/-- The exact parser cost includes guarded unary header parsing and
the entire original Boolean gate and output tables. -/
def initialSourceReadCost
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) : ℕ :=
  3 + (((100 * (N + 1) + 16) +
      (100 * (M + 1) + 16) +
      (100 * (gates + 1) + 16)) +
    (4 +
      ((500 * ((boolGateTableBits
        (N * Nat.size M) gates C.circuit.gate).length + 1) + 108) *
        gates + 6) +
      ((100 * (gates + 1) + 23) * N + 6)))

/-- The typed public source starts with zeroed arrays and is parsed
without preloaded gate data or dimension registers. -/
theorem initializeAndReadStrongSpernerSource_run
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (q : ℕ)
    (hB : 8 < B)
    (hword : (strongSpernerCircuitBits C).length + 2 < B)
    (hinputs : N * Nat.size M < B) :
    let input := (strongSpernerCircuitBits C).length ::
      bitWords (strongSpernerCircuitBits C)
    let σ := initEnv (physicalArrayCapacity C q) input
    ∃ τ, Run B initializeAndReadStrongSpernerSource σ τ
        (initialSourceReadCost C) ∧
      RawSourceDescriptorArrays C τ ∧
      τ.vars "source.N" = N ∧
      τ.vars "source.M" = M ∧
      τ.vars "source.gates" = gates ∧
      τ.inp = [] ∧
      τ.vars "input.remaining" = 0 ∧
      τ.vars "input.valid" = 1 ∧
      τ.out = [] ∧
      (∀ a, (τ.arrs a).length = physicalArrayCapacity C q a) ∧
      (∀ a, a ∉ readStrongSpernerRawSource.warrs →
        τ.arrs a = List.replicate (physicalArrayCapacity C q a) 0) := by
  dsimp
  let bits := strongSpernerCircuitBits C
  let σ := initEnv (physicalArrayCapacity C q)
    (bits.length :: bitWords bits)
  have hbounded : σ.InpBounded B := by
    intro v hv
    simp only [σ, initEnv, List.mem_cons] at hv
    rcases hv with rfl | hv
    · dsimp [bits] at *
      omega
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
      cases b <;> simp [bitWord] <;> omega
  have hlength : bits.length = (bitWords bits).length := by
    simp [bitWords]
  obtain ⟨υ, rStart, hinυ, hRemainingυ,
    hValidυ, hBoundedυ, _⟩ :=
    (startInput_spec B (bitWords bits) (by omega)) σ
      ⟨by simp [σ, initEnv, hlength], hbounded⟩
  have hrawσ := initial_raw_prefixes C q
    (bits.length :: bitWords bits)
  have hArraysυ : υ.arrs = σ.arrs :=
    rStart.frame_arrs_eqOn (by decide)
  have hd := dimensions_le_word_length C
  obtain ⟨τ, rParse, hRawτ, hNτ, hMτ, hGτ,
    hinτ, hRemainingτ, hValidτ, _, houtτ⟩ :=
    (readStrongSpernerRawSource_spec C hB
      (by dsimp [bits] at *; omega)
      (by dsimp [bits] at *; omega)
      (by dsimp [bits] at *; omega)
      hinputs
      (by simpa [bitWords, bits] using
        (show bits.length < B by dsimp [bits] at *; omega)))
      υ ⟨by simpa only [StrongSpernerRawGateArraysRAM.RawGatePrefixes, hArraysυ, σ] using hrawσ.1,
        by simpa only [StrongSpernerRawOutputRAM.RawOutputPrefix, hArraysυ, σ] using hrawσ.2,
        hinυ, by simpa [hinυ] using hRemainingυ,
        hValidυ, hBoundedυ⟩
  have rAll : Run B initializeAndReadStrongSpernerSource σ τ
      (initialSourceReadCost C) := by
    simpa [initializeAndReadStrongSpernerSource,
      initialSourceReadCost, bits] using rStart.seq rParse
  refine ⟨τ, rAll, hRawτ, hNτ, hMτ, hGτ,
    hinτ, hRemainingτ, hValidτ, ?_, ?_, ?_⟩
  · rw [houtτ, rStart.out_eq (by decide)]
    rfl
  · intro a
    exact run_initial_array_length
      (physicalArrayCapacity C q)
      (bits.length :: bitWords bits) rAll a
  · intro a ha
    rw [rParse.frame_arr a ha, hArraysυ]
    rfl

/-- A simple quadratic bounds the full original source parser in the
actual public input length, including physically reading its tables. -/
theorem initialSourceReadCost_le_inputPolynomial
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) :
    initialSourceReadCost C ≤
      2000 * ((strongSpernerCircuitBits C).length + 1) ^ 2 := by
  let L := (strongSpernerCircuitBits C).length
  have hd := dimensions_le_word_length C
  have hN : N ≤ L := by omega
  have hM : M ≤ L := by omega
  have hg : gates ≤ L := by omega
  have htable :
      (boolGateTableBits (N * Nat.size M) gates C.circuit.gate).length ≤
        L := by
    dsimp [L]
    simp only [strongSpernerCircuitBits, List.length_append]
    omega
  have hproduct :
      (500 * ((boolGateTableBits
        (N * Nat.size M) gates C.circuit.gate).length + 1) + 108) *
          gates ≤ (500 * (L + 1) + 108) * L := by
    exact Nat.mul_le_mul (by omega) hg
  have houtputs : (100 * (gates + 1) + 23) * N ≤
      (100 * (L + 1) + 23) * L := by
    exact Nat.mul_le_mul (by omega) hN
  dsimp [initialSourceReadCost]
  change _ ≤ 2000 * (L + 1) ^ 2
  nlinarith

end StrongSpernerInitialSourceRAM
end FairDivision.FE.Hardness
