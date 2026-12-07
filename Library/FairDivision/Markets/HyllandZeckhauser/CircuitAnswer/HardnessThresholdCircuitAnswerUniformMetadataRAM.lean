import Algorithms.Complexity.WordPrograms.HardnessLiteralBitEmitterRAM
import Lax109476Proofs.RamInput

/-!
# Fixed physical metadata reader for the circuit-answer machine

The interstage natural-word tape begins with the source's original-wire
count and threshold-coordinate count, followed by Boolean coordinate
bits. The word RAM's ordinary physical length prefix precedes these
logical words. This fixed command reads both counts with safe input
operations and leaves the remaining tape ready for the rational parser.
The command text is independent of both dimensions.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitAnswerUniformMetadataRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamInput
open LiteralBitEmitterRAM

/-- Read the ordinary physical length header, then the two numeric
metadata words carried by the intermediate answer tape. -/
def readCircuitAnswerMetadata : Com :=
  .seq startInput
    (.seq (safeRead "circuit.count")
      (safeRead "circuit.coord.count"))

/-- On a canonical intermediate tape, both counts are loaded exactly
and the Boolean coordinate payload remains untouched. -/
theorem readCircuitAnswerMetadata_spec
    (B n N : ℕ) (bits : List Bool)
    (hB : 1 < B)
    (hlen : bits.length + 2 < B) :
    Spec B
      (fun σ =>
        σ.inp = (bits.length + 2) ::
          n :: N :: bitWords bits ∧
        σ.InpBounded B)
      readCircuitAnswerMetadata
      (fun σ τ =>
        τ.vars "circuit.count" = n ∧
        τ.vars "circuit.coord.count" = N ∧
        τ.inp = bitWords bits ∧
        τ.vars "input.remaining" =
          (bitWords bits).length ∧
        τ.vars "input.valid" = 1 ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      21 := by
  intro σ ⟨hinp, hbounded⟩
  have hprefix :
      (n :: N :: bitWords bits).length =
        bits.length + 2 := by
    simp [bitWords]
  obtain ⟨υ, hstart, hinpυ, hremainingυ,
    hvalidυ, hboundedυ, _⟩ :=
    startInput_spec B (n :: N :: bitWords bits)
      hB σ ⟨by simpa [hprefix] using hinp,
        hbounded⟩
  have hfirstLen :
      (n :: N :: bitWords bits).length < B := by
    simpa [hprefix] using hlen
  obtain ⟨θ, hfirst, hnθ, hinpθ,
    hremainingθ, hvalidθ⟩ :=
    safeRead_spec B "circuit.count"
      (n :: N :: bitWords bits) 1
      hB hfirstLen (by omega)
      (by decide) (by decide)
      υ ⟨hinpυ, hremainingυ, hvalidυ,
        hboundedυ⟩
  have hsecondLen :
      (N :: bitWords bits).length < B := by
    simp [bitWords] at hfirstLen ⊢
    omega
  have hinpθ' : θ.inp = N :: bitWords bits := by
    simpa using hinpθ
  have hremainingθ' : θ.vars "input.remaining" =
      (N :: bitWords bits).length := by
    simpa using hremainingθ
  have hvalidθ' : θ.vars "input.valid" = 1 := by
    simpa using hvalidθ
  obtain ⟨τ, hsecond, hNτ, hinpτ,
    hremainingτ, hvalidτ⟩ :=
    safeRead_spec B "circuit.coord.count"
      (N :: bitWords bits) 1
      hB hsecondLen (by omega)
      (by decide) (by decide)
      θ ⟨hinpθ', hremainingθ', hvalidθ',
        hfirst.inpBounded hboundedυ⟩
  have hnτ : τ.vars "circuit.count" = n := by
    rw [hsecond.frame_var "circuit.count"
      (by decide)]
    simpa using hnθ
  have hboundedτ : τ.InpBounded B :=
    hsecond.inpBounded
      (hfirst.inpBounded hboundedυ)
  have houtτ : τ.out = σ.out := by
    rw [hsecond.out_eq (by decide),
      hfirst.out_eq (by decide),
      hstart.out_eq (by decide)]
  refine ⟨τ, ?_, hnτ, ?_, ?_, ?_, ?_,
    hboundedτ, houtτ⟩
  · simpa [readCircuitAnswerMetadata]
      using hstart.seq (hfirst.seq hsecond)
  · simpa using hNτ
  · simpa using hinpτ
  · simpa using hremainingτ
  · simpa using hvalidτ

end CircuitAnswerUniformMetadataRAM
end FairDivision.FE.Hardness
