import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeBinaryHeaderRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketBitGraphHeaderRAM
import Mathlib.Tactic

/-!
# Safe public natural header reader

The existing FE self-delimiting natural field is parsed by one safe
unary loop followed by one safe counted binary loop. The physical
remaining-length register is carried through both.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitSafeNatHeaderRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open GraphBitHeaderRAM LiteralBitEmitterRAM
open CircuitSafeUnaryRAM
open CircuitSafeBinaryHeaderRAM

def readSafeNatHeader : Com :=
  .seq readSafeUnaryHeader
    readSafeBinaryHeader

theorem readSafeNatHeader_canonical
    (B n : ℕ) (tail : List ℕ)
    (hbinaryB : 2 ^ (Nat.size n + 1) < B)
    (hinputB :
      (bitWords
        (FairDivision.FE.lengthPrefixedNatBits n) ++
        tail).length < B) :
    Spec B
      (fun σ =>
        σ.inp = bitWords
          (FairDivision.FE.lengthPrefixedNatBits n) ++
            tail ∧
        σ.vars "input.remaining" =
          (bitWords
            (FairDivision.FE.lengthPrefixedNatBits n) ++
            tail).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      readSafeNatHeader
      (fun σ τ =>
        τ.vars "graph.header.decoded" = n ∧
        τ.inp = tail ∧
        τ.vars "input.remaining" = tail.length ∧
        τ.vars "input.valid" = 1 ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      ((100 * (Nat.size n + 1) + 14) +
        (44 * Nat.size n + 22)) := by
  intro σ ⟨hin, hremaining, hvalid, hbounded⟩
  have hone : 1 < B := by
    have hpow : 2 ^ 1 ≤
        2 ^ (Nat.size n + 1) :=
      Nat.pow_le_pow_right
        (by decide) (by omega)
    norm_num at hpow
    omega
  have hsizeB : Nat.size n + 1 < B := by
    have hself :
        Nat.size n + 1 <
          2 ^ (Nat.size n + 1) :=
      Nat.lt_two_pow_self
    omega
  have hunaryInput :
      σ.inp =
        List.replicate (Nat.size n) 1 ++
          0 :: (bitWords
            (Computability.encodeNat n) ++ tail) := by
    rw [hin]
    exact bitWords_lengthPrefixedNatBits n tail
  have hunaryRemaining :
      σ.vars "input.remaining" =
        (List.replicate (Nat.size n) 1 ++
          0 :: (bitWords
            (Computability.encodeNat n) ++
              tail)).length := by
    rw [hremaining]
    rw [bitWords_lengthPrefixedNatBits]
  have hunaryLength :
      (List.replicate (Nat.size n) 1 ++
        0 :: (bitWords
          (Computability.encodeNat n) ++
            tail)).length < B := by
    rw [← bitWords_lengthPrefixedNatBits]
    exact hinputB
  obtain ⟨υ, hrUnary, hlenυ, _,
    hinυ, hremainingυ, hvalidυ,
    hboundedυ, houtυ⟩ :=
    (readSafeUnaryHeader_spec B
      (Nat.size n)
      (bitWords (Computability.encodeNat n) ++
        tail) hone hsizeB hunaryLength)
      σ ⟨hunaryInput, hunaryRemaining,
        hvalid, hbounded⟩
  have hbinaryInput :
      (bitWords (Computability.encodeNat n) ++
        tail).length < B := by
    simp only [List.length_append,
      List.length_replicate,
      List.length_cons] at hunaryLength ⊢
    omega
  obtain ⟨τ, hrBinary, hdecodedτ,
    _, hinτ, hremainingτ, hvalidτ,
    hboundedτ, houtτ⟩ :=
    (readSafeBinaryHeader_canonical
      B n tail hbinaryB hbinaryInput)
      υ ⟨hlenυ, hinυ, hremainingυ,
        hvalidυ, hboundedυ⟩
  refine ⟨τ, ?_, hdecodedτ,
    hinτ, hremainingτ, hvalidτ,
    hboundedτ, ?_⟩
  · simpa [readSafeNatHeader] using
      hrUnary.seq hrBinary
  · rw [houtτ, houtυ]

end CircuitSafeNatHeaderRAM
end FairDivision.FE.Hardness
