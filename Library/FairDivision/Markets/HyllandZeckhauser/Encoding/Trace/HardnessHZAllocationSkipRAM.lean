import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZPriceTableRAM

/-!
# Costed validation and discard of HZ allocation entries

The threshold-answer reduction needs only prices, but it must cross all
`A²` allocation entries and reject truncated entry framing. The same
arbitrary-symbol reader is used, with no rational finalization or array
store. This is the first pass of the complete accepted-word machine.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZAllocationSkipRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open HZTaggedEntryLoopRAM HZTaggedSymbolInputRAM
open HZPriceTableRAM

/-- Read and discard a public number of framed rational entries. -/
def skipHZAllocationEntries : ℕ → Com
  | 0 => .skip
  | count + 1 =>
      .seq readRationalEntrySymbols
        (skipHZAllocationEntries count)

/-- Exact additive instruction allowance for the validated entries. -/
def allocationSkipBudget :
    List (List (Bool ⊕ Bool)) → ℕ
  | [] => 1
  | symbols :: rest =>
      100 * symbols.length + 30 +
        allocationSkipBudget rest

/-- A complete allocation-prefix trace can be crossed within a word bound
whose logarithm is linear in the answer length. Arrays and output remain
unchanged because the reader only updates parser registers and input. -/
theorem skipHZAllocationEntries_spec
    (B : ℕ)
    (symbols : List (List (Bool ⊕ Bool)))
    (tail : List Bool)
    (hB : 2 ^ ((entryBlocksBits symbols ++ tail).length + 1) < B) :
    Spec B
      (fun σ =>
        σ.inp = bitWords (entryBlocksBits symbols ++ tail) ∧
        σ.vars "input.remaining" =
          (bitWords (entryBlocksBits symbols ++ tail)).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      (skipHZAllocationEntries symbols.length)
      (fun σ τ =>
        τ.inp = bitWords tail ∧
        τ.vars "input.remaining" = (bitWords tail).length ∧
        τ.vars "input.valid" = 1 ∧
        τ.arrs = σ.arrs ∧ τ.out = σ.out)
      (allocationSkipBudget symbols) := by
  induction symbols with
  | nil =>
      intro σ ⟨hinp, hremaining, hvalid, _⟩
      refine ⟨σ, ?_, ?_, ?_, ?_, rfl, rfl⟩
      · simpa [skipHZAllocationEntries,
          allocationSkipBudget] using
          (Run.skip (B := B) (σ := σ))
      · simpa [entryBlocksBits] using hinp
      · simpa [entryBlocksBits] using hremaining
      · exact hvalid
  | cons head rest ih =>
      intro σ ⟨hinp, hremaining,
        hvalid, hbounded⟩
      let restBits := entryBlocksBits rest ++ tail
      have hbits : entryBlocksBits (head :: rest) ++ tail =
          framedEntryBits head restBits := by
        simp [entryBlocksBits, restBits,
          framedEntryBits, List.append_assoc]
      have hwordBound :
          2 ^ ((framedEntryBits head restBits).length + 1) < B := by
        simpa [hbits] using hB
      obtain ⟨hentryB, htracksB⟩ :=
        entryBoundsOfWholeWord B head restBits hwordBound
      have hBsmall : 2 < B := by
        have hpow : 2 ≤
            2 ^ ((framedEntryBits head restBits).length + 1) := by
          exact Nat.pow_le_pow_right (by decide : 0 < 2)
            (show 1 ≤ (framedEntryBits head restBits).length + 1 by omega)
        omega
      obtain ⟨υ, hread, hinpυ, hremainingυ,
        hvalidυ, _, _, houtυ⟩ :=
        readRationalEntrySymbols_spec B head restBits
          hBsmall hentryB htracksB σ
          ⟨by simpa [hbits] using hinp,
            by simpa [hbits] using hremaining,
            hvalid, hbounded⟩
      have htailLength : restBits.length ≤
          (framedEntryBits head restBits).length := by
        rw [framedEntryBits_length]
        omega
      have htailBound :
          2 ^ (restBits.length + 1) < B :=
        (Nat.pow_le_pow_right (by decide : 0 < 2)
          (by omega)).trans_lt hwordBound
      obtain ⟨τ, htail, hfinalInp,
        hfinalRemaining, hfinalValid,
        hfinalArrs, hfinalOut⟩ :=
        ih (by simpa [restBits] using htailBound)
          υ ⟨by simpa [restBits] using hinpυ,
            by simpa [restBits] using hremainingυ,
            hvalidυ, hread.inpBounded hbounded⟩
      have hrun : Run B
          (skipHZAllocationEntries (head :: rest).length)
          σ τ (allocationSkipBudget (head :: rest)) := by
        simpa [skipHZAllocationEntries,
          allocationSkipBudget,
          Nat.add_assoc] using hread.seq htail
      refine ⟨τ, hrun, hfinalInp, hfinalRemaining,
        hfinalValid, ?_, ?_⟩
      · exact hfinalArrs.trans (hread.frame_arrs_eqOn (by decide))
      · rw [hfinalOut, houtυ]

end HZAllocationSkipRAM
end FairDivision.FE.Hardness
