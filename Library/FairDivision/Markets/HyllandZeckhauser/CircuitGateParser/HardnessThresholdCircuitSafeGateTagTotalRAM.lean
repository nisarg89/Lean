import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeGateTagTruncatedRAM
import Mathlib.Tactic

/-!
# Total two-bit tag reader on Boolean source suffixes

Every source suffix either lacks two words, has the unused `11` tag,
or yields one of the three public gate kinds. The fixed physical
reader records that split in `input.valid`. Source staged without
elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitSafeGateTagTotalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitSafeGateTagRAM
open CircuitSafeGateTagTruncatedRAM
open LiteralBitEmitterRAM

/-- Fixed-cost total gate-tag read, with exact success code. -/
theorem readSafeGateTag_boolean_total
    (B : ℕ) (bits : List Bool)
    (σ : Env)
    (hB : 3 < B)
    (hinput : bits.length < B)
    (hin : σ.inp = bitWords bits)
    (hremaining :
      σ.vars "input.remaining" = bits.length)
    (hvalid : σ.vars "input.valid" = 1)
    (hbounded : σ.InpBounded B) :
    ∃ τ, Run B readSafeGateTag σ τ 60 ∧
      τ.vars "input.remaining" =
        τ.inp.length ∧
      (τ.vars "input.valid" = 0 ∨
        ∃ a b tail,
          bits = a :: b :: tail ∧
          2 * bitWord a + bitWord b < 3 ∧
          τ.vars "gate.kind" =
            2 * bitWord a + bitWord b ∧
          τ.vars "input.valid" = 1 ∧
          τ.inp = bitWords tail) ∧
      τ.InpBounded B ∧
      τ.out = σ.out := by
  cases bits with
  | nil =>
      obtain ⟨τ, hr, _, hvalidτ,
        hinτ, hremainingτ,
        hboundedτ, houtτ⟩ :=
        readSafeGateTag_empty B σ hB
          (by simpa [bitWords] using hin)
          hremaining hvalid hbounded
      refine ⟨τ, hr, ?_,
        Or.inl hvalidτ,
        hboundedτ, houtτ⟩
      simpa [hinτ] using hremainingτ
  | cons a rest =>
      cases rest with
      | nil =>
          obtain ⟨τ, hr, _, hvalidτ,
            hinτ, hremainingτ,
            hboundedτ, houtτ⟩ :=
            readSafeGateTag_singleton
              B a σ hB
              (by simpa [bitWords]
                using hin)
              (by simpa using hremaining)
              hvalid hbounded
          refine ⟨τ, hr, ?_,
            Or.inl hvalidτ,
            hboundedτ, houtτ⟩
          simpa [hinτ] using hremainingτ
      | cons b tail =>
          have hinputWords :
              (bitWord a :: bitWord b ::
                bitWords tail).length < B := by
            simpa [bitWords] using hinput
          obtain ⟨τ, hr, hkindτ,
            hinτ, hremainingτ,
            hvalidτ, hboundedτ,
            houtτ⟩ :=
            readSafeGateTag_complete
              B a b (bitWords tail) σ
              hB hinputWords
              (by simpa [bitWords]
                using hin)
              (by simpa [bitWords]
                using hremaining)
              hvalid hbounded
          by_cases hgood :
              2 * bitWord a +
                bitWord b < 3
          · refine ⟨τ, hr, ?_,
              Or.inr ⟨a, b, tail, rfl,
                hgood, hkindτ, ?_,
                hinτ⟩,
              hboundedτ, houtτ⟩
            · simpa [hinτ, bitWords]
                using hremainingτ
            · simpa [hgood] using
                hvalidτ
          · refine ⟨τ, hr, ?_,
              Or.inl ?_,
              hboundedτ, houtτ⟩
            · simpa [hinτ, bitWords]
                using hremainingτ
            · simpa [hgood] using
                hvalidτ

end CircuitSafeGateTagTotalRAM
end FairDivision.FE.Hardness
