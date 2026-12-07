import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitVertexStepRAM
import Mathlib.Data.List.OfFn

/-!
# Counted physical writer for the original Pure-Circuit wires

The threshold answer has `n + 4g` rational entries. Original wires
occupy the first `n` entries. This fixed IMP+ while loop visits exactly
those entries, classifies each rational coordinate, and emits the
public two-bit Pure-Circuit assignment word in wire order.

The parsed coordinate array and the two exact rational thresholds are
inputs to this loop. The separate parser module provides the array on
accepted answer records; initializing the threshold constants and an
all-word malformed guard are further composition obligations.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitVertexLoopRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RationalArithmeticBounds
open LiteralBitEmitterRAM CircuitVertexStepRAM

/-- The exact circuit-wire assignment computed by the manuscript's
threshold decoder from the first `n` rational graph coordinates. -/
def decodedWireValues {n gates : ℕ}
    (z : Fin (n + gates * 4) → ℚ) : Fin n → PureValue :=
  fun v => thresholdDecodeRational thresholdTolerance
    (z (thresholdGadgetVertexEquiv n gates (thresholdOriginal v)))

/-- Prefix of the public two-bit circuit answer after `i` wires. -/
def wirePrefixBits {n gates : ℕ}
    (z : Fin (n + gates * 4) → ℚ) (i : ℕ) : List Bool :=
  ((List.ofFn (decodedWireValues z)).take i).flatMap pureValueBits

private theorem pureAssignmentBits_eq_flatMap
    (n : ℕ) (x : Fin n → PureValue) :
    pureAssignmentBits n x = (List.ofFn x).flatMap pureValueBits := by
  induction n with
  | zero => simp [pureAssignmentBits]
  | succ n ih =>
      simp only [pureAssignmentBits, List.ofFn_succ, ih, List.flatMap_cons]
      rfl

/-- State relation for the entire original-wire traversal. -/
def WireWriterInvariant
    {n gates : ℕ} (z : Fin (n + gates * 4) → ℚ)
    (O : List ℕ) (σ : Env) : Prop :=
  Represents "circuit.coord" (List.ofFn z) σ ∧
  Value "threshold.kappa" thresholdTolerance σ ∧
  Value "threshold.upper" (1 - thresholdTolerance) σ ∧
  σ.vars "circuit.count" = n ∧
  σ.vars "circuit.i" ≤ n ∧
  σ.out = O ++ bitWords (wirePrefixBits z (σ.vars "circuit.i"))

/-- One loop step advances the prefix invariant by one two-bit value. -/
theorem emitOriginalWireStep_invariant
    {n gates : ℕ} (B M : ℕ)
    (z : Fin (n + gates * 4) → ℚ) (O : List ℕ)
    (hB : 2 * M ^ 2 + 3 < B)
    (hN : n + gates * 4 < B)
    (hz : ∀ i, Height (z i) M)
    (hκ : Height thresholdTolerance M)
    (hupper : Height ((1 : ℚ) - thresholdTolerance) M) :
    Spec B
      (fun σ => WireWriterInvariant z O σ ∧
        σ.vars "circuit.i" < n)
      emitOriginalWireStep
      (fun σ τ => WireWriterInvariant z O τ ∧
        τ.vars "circuit.i" = σ.vars "circuit.i" + 1)
      157 := by
  intro σ ⟨⟨hrep, hκσ, hupperσ, hcount,
    hle, hout⟩, hlt⟩
  let i := σ.vars "circuit.i"
  let v : Fin n := ⟨i, hlt⟩
  obtain ⟨τ, hrun, hrepτ, hκτ, hupperτ,
    hnext, hwrite⟩ :=
    emitOriginalWireStep_spec B M z v hB hN
      hz hκ hupper σ ⟨hrep, hκσ, hupperσ, rfl⟩
  have hcountτ : τ.vars "circuit.count" = n := by
    rw [hrun.frame_var "circuit.count" (by decide)]
    exact hcount
  have hindex : τ.vars "circuit.i" = i + 1 := hnext
  have hprefix : τ.out =
      O ++ bitWords (wirePrefixBits z (i + 1)) := by
    rw [hwrite, hout]
    have hiList : i < (List.ofFn (decodedWireValues z)).length := by
      simpa [i] using hlt
    unfold wirePrefixBits
    rw [List.take_succ_eq_append_getElem hiList]
    simp [bitWords, List.flatMap_append,
      List.map_append, List.getElem_ofFn,
      decodedWireValues, v, i, List.append_assoc]
  refine ⟨τ, hrun, ?_, ?_⟩
  · exact ⟨hrepτ, hκτ, hupperτ, hcountτ,
      by rw [hindex]; omega,
      by simpa [hindex] using hprefix⟩
  · simpa [i] using hindex

/-- Initialize the cursor and traverse all original source wires. -/
def emitAllOriginalWires : Com :=
  .seq (.assign "circuit.i" (.lit 0))
    (.while (.lt (.var "circuit.i")
      (.var "circuit.count")) emitOriginalWireStep)

/-- The counted machine appends exactly the Pure-Circuit assignment
word obtained by the semantic threshold decoder. -/
theorem emitAllOriginalWires_spec
    {n gates : ℕ} (B M : ℕ)
    (z : Fin (n + gates * 4) → ℚ)
    (hB : 2 * M ^ 2 + 3 < B)
    (hN : n + gates * 4 < B)
    (hz : ∀ i, Height (z i) M)
    (hκ : Height thresholdTolerance M)
    (hupper : Height ((1 : ℚ) - thresholdTolerance) M) :
    Spec B
      (fun σ =>
        Represents "circuit.coord" (List.ofFn z) σ ∧
        Value "threshold.kappa" thresholdTolerance σ ∧
        Value "threshold.upper" (1 - thresholdTolerance) σ ∧
        σ.vars "circuit.count" = n)
      emitAllOriginalWires
      (fun σ τ =>
        τ.out = σ.out ++ bitWords
          (pureAssignmentBits n (decodedWireValues z)) ∧
        τ.vars "circuit.i" = n)
      (161 * n + 6) := by
  have hnB : n < B := by omega
  let I := WireWriterInvariant z
  intro σ ⟨hrep, hκσ, hupperσ, hcount⟩
  have hpre : I σ.out (σ.setVar "circuit.i" 0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [Represents] using hrep
    · simpa [Value] using hκσ
    · simpa [Value] using hupperσ
    · simpa using hcount
    · simp
    · simp [wirePrefixBits, bitWords]
  have hloop := Spec.forRangeZero
    "circuit.i" "circuit.count" (I σ.out)
    n 157 hnB
    (fun _ h => h.2.2.2.2.1)
    (fun _ h => h.2.2.2.1)
    (emitOriginalWireStep_invariant B M z σ.out
      hB hN hz hκ hupper)
  obtain ⟨τ, hrun, hfinal, hindex⟩ := hloop σ hpre
  have hout : τ.out = σ.out ++ bitWords
      (pureAssignmentBits n (decodedWireValues z)) := by
    have h := hfinal.2.2.2.2.2
    rw [hindex] at h
    have hAll : (List.ofFn (decodedWireValues z)).take n = List.ofFn (decodedWireValues z) :=
      List.take_of_length_le (by simp)
    simpa [wirePrefixBits, hAll, pureAssignmentBits_eq_flatMap] using h
  exact ⟨τ, by simpa [emitAllOriginalWires]
      using hrun, hout, hindex⟩

end CircuitVertexLoopRAM
end FairDivision.FE.Hardness
