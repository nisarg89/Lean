import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZPriceTableRAM
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZMalformedEntryRAM

/-!
# Total guarded traversal of HZ allocation entries

The allocation field contains `A²` rational entries whose values are not
used by the threshold decoder. This command validates each entry and stops
as soon as `safeRead` detects truncation. The theorem covers arbitrary
Boolean input words and follows the public `decodeEntryTrace` decision on
every word, with a uniform linear input-length and entry-count allowance.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZGuardedAllocationRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM HZTaggedSymbolInputRAM
open HZTaggedEntryLoopRAM HZEntryTrace
open HZPriceTableRAM HZMalformedEntryRAM

/-- Validate a public number of HZ allocation entries, stopping at the
first truncated entry. -/
def guardedSkipEntries : ℕ → Com
  | 0 => .skip
  | count + 1 =>
      .seq readRationalEntrySymbols
        (.ite (.eq (.var "input.valid") (.lit 1))
          (guardedSkipEntries count) .skip)

/-- The machine result of the guarded allocation pass agrees with the
source trace parser on both accepted and malformed inputs. -/
theorem guardedSkipEntries_spec
    (B count : ℕ) (bits : List Bool)
    (hB : 2 ^ (bits.length + 1) < B) :
    Spec B
      (fun σ =>
        σ.inp = bitWords bits ∧
        σ.vars "input.remaining" = (bitWords bits).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      (guardedSkipEntries count)
      (fun σ τ =>
        (match decodeEntryTrace count bits with
          | none =>
              τ.inp = [] ∧
              τ.vars "input.remaining" = 0 ∧
              τ.vars "input.valid" = 0
          | some trace =>
              τ.inp = bitWords trace.rest ∧
              τ.vars "input.remaining" =
                (bitWords trace.rest).length ∧
              τ.vars "input.valid" = 1) ∧
        τ.out = σ.out)
      (100 * bits.length + 200 * count + 5) := by
  induction count generalizing bits with
  | zero =>
      intro σ ⟨hinp, hremaining, hvalid, _⟩
      refine ⟨σ, ?_, ?_⟩
      · exact (Run.skip (B := B) (σ := σ)).mono
          (by omega)
      · simpa [guardedSkipEntries, decodeEntryTrace]
          using (show σ.inp = bitWords bits ∧
            σ.vars "input.remaining" =
              (bitWords bits).length ∧
            σ.vars "input.valid" = 1 ∧
            σ.out = σ.out from
            ⟨hinp, hremaining, hvalid, rfl⟩)
  | succ count ih =>
      intro σ ⟨hinp, hremaining, hvalid, hbounded⟩
      have hTwo : 2 ≤ 2 ^ (bits.length + 1) := by
        have hPositive : 0 < 2 ^ bits.length := by positivity
        rw [pow_succ]
        omega
      have hSmall : 2 < B := hTwo.trans_lt hB
      cases hfirst :
          FairDivision.FE.parseRationalEntryPrefix bits with
      | none =>
          obtain ⟨υ, hread, hinpυ, hremainingυ,
            hvalidυ, houtυ⟩ :=
            rejectedEntryRAM_spec B bits hB hfirst
              σ ⟨hinp, hremaining, hvalid, hbounded⟩
          have hcond :
              (Cond.eq (.var "input.valid") (.lit 1)).evalB B υ =
                some false := by
            simpa [hvalidυ] using
              (evalB_condEq
                (evalB_var (B := B) (σ := υ)
                  (x := "input.valid") (by
                    rw [hvalidυ]
                    omega))
                (evalB_lit (B := B) (σ := υ)
                  (by omega : 1 < B)))
          have hskip : Run B (.skip : Com) υ υ 1 :=
            Run.skip
          have hbranch := Run.ite_false
            (c := guardedSkipEntries count)
            hcond hskip
          have hrun : Run B
              (guardedSkipEntries (count + 1)) σ υ
              (100 * bits.length +
                200 * (count + 1) + 5) := by
            simpa [guardedSkipEntries] using
              (hread.seq hbranch).mono
                (by simp only [Cond.size, Expr.size]; omega)
          refine ⟨υ, hrun, ?_⟩
          simpa [decodeEntryTrace, hfirst]
            using (show (υ.inp = [] ∧
              υ.vars "input.remaining" = 0 ∧
              υ.vars "input.valid" = 0) ∧
              υ.out = σ.out from
              ⟨⟨hinpυ, hremainingυ, hvalidυ⟩, houtυ⟩)
      | some pair =>
          rcases pair with ⟨symbols, tail⟩
          have hshape :=
            parseRationalEntryPrefix_success_shape
              bits symbols tail hfirst
          have hframed : bits =
              framedEntryBits symbols tail := by
            simpa [framedEntryBits] using hshape
          have hentryPower :
              2 ^ ((framedEntryBits symbols tail).length + 1) <
                B := by
            simpa [hframed] using hB
          obtain ⟨hentryLen, htracks⟩ :=
            entryBoundsOfWholeWord B symbols tail hentryPower
          obtain ⟨υ, hread, hinpυ, hremainingυ,
            hvalidυ, _, _, houtυ⟩ :=
            readRationalEntrySymbols_spec B symbols tail
              (by omega) hentryLen htracks
              σ ⟨by simpa [hframed] using hinp,
                by simpa [hframed] using hremaining,
                hvalid, hbounded⟩
          have htailPower : 2 ^ (tail.length + 1) < B := by
            have hlen : tail.length ≤ bits.length := by
              rw [hframed, framedEntryBits_length]
              omega
            exact (Nat.pow_le_pow_right
              (by decide : 0 < 2) (by omega)).trans_lt hB
          obtain ⟨τ, htailRun, htailResult,
            houtτ⟩ :=
            ih tail htailPower υ
              ⟨hinpυ, hremainingυ, hvalidυ,
                hread.inpBounded hbounded⟩
          have hcond :
              (Cond.eq (.var "input.valid") (.lit 1)).evalB B υ =
                some true := by
            simpa [hvalidυ] using
              (evalB_condEq
                (evalB_var (B := B) (σ := υ)
                  (x := "input.valid") (by
                    rw [hvalidυ]
                    omega))
                (evalB_lit (B := B) (σ := υ)
                  (by omega : 1 < B)))
          have hbranch := Run.ite_true
            (d := (.skip : Com)) hcond htailRun
          have hrun : Run B
              (guardedSkipEntries (count + 1)) σ τ
              (100 * bits.length +
                200 * (count + 1) + 5) := by
            have hlen : symbols.length + tail.length ≤
                bits.length := by
              rw [hframed, framedEntryBits_length]
              omega
            simpa [guardedSkipEntries] using
              (hread.seq hbranch).mono
                (by simp only [Cond.size, Expr.size]; omega)
          refine ⟨τ, hrun, ?_⟩
          constructor
          · cases htail : decodeEntryTrace count tail <;>
              simpa [decodeEntryTrace, hfirst, htail] using htailResult
          · rw [houtτ, houtυ]

end HZGuardedAllocationRAM
end FairDivision.FE.Hardness
