import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZGuardedPriceEntryRAM
import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZPriceTableRAM
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZMalformedEntryRAM
import FairDivision.Markets.HyllandZeckhauser.Encoding.Trace.HardnessHZEntryTrace
import ArithmeticPrograms.Rational.RationalEntryFraming

/-!
# Total guarded traversal of HZ price entries

The public number of price entries is read from the HZ answer tape. Each
entry is first scanned as tagged symbols; the validity flag is checked
before its binary tracks are finalized and its rational value stored.
Thus a malformed price record terminates without asking the arithmetic
routine to interpret an incomplete entry. The accepted branch retains the
exact public price vector.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZGuardedPricesRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open LiteralBitEmitterRAM HZTaggedSymbolInputRAM
open HZTaggedEntryLoopRAM HZEntryTrace
open HZPriceTableRAM HZPriceEntryRAM
open HZMalformedEntryRAM HZGuardedPriceEntryRAM

/-- Read exactly a public count of prices, stopping before finalization
at the first malformed tagged rational entry. -/
def guardedReadPrices (a : String) (i : ℕ) : ℕ → Com
  | 0 => .skip
  | count + 1 =>
      .seq (.assign "vec.i" (.lit i))
        (.seq readRationalEntrySymbols
          (.ite (.eq (.var "input.valid") (.lit 1))
            (.seq (finishAndStorePrice a)
              (guardedReadPrices a (i + 1) count))
            .skip))

/-- The guarded price traversal has the source trace parser's exact
accepted/malformed decision. On success it stores the same canonical
rationals as the original FE HZ answer decoder. -/
theorem guardedReadPrices_spec
    (B i count : ℕ) (a : String)
    (prices : List ℚ) (bits : List Bool)
    (hB : 2 ^ (bits.length + 1) < B)
    (hpricesB : prices.length < B)
    (hspace : i + count ≤ prices.length) :
    Spec B
      (fun σ =>
        Represents a prices σ ∧
        σ.inp = bitWords bits ∧
        σ.vars "input.remaining" = (bitWords bits).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      (guardedReadPrices a i count)
      (fun σ τ =>
        (match decodeEntryTrace count bits with
          | none =>
              τ.inp = [] ∧
              τ.vars "input.remaining" = 0 ∧
              τ.vars "input.valid" = 0
          | some trace =>
              Represents a
                (overwritePrices prices i
                  (trace.symbols.map
                    decodeRationalSymbolsDirect)) τ ∧
              τ.inp = bitWords trace.rest ∧
              τ.vars "input.remaining" =
                (bitWords trace.rest).length ∧
              τ.vars "input.valid" = 1) ∧
        τ.out = σ.out)
      (200 * bits.length + 300 * count + 5) := by
  induction count generalizing i prices bits with
  | zero =>
      intro σ ⟨hrep, hinp, hremaining,
        hvalid, _⟩
      refine ⟨σ, (Run.skip (B := B) (σ := σ)).mono
        (by omega), ?_⟩
      simpa [decodeEntryTrace, overwritePrices]
        using (show (Represents a prices σ ∧
          σ.inp = bitWords bits ∧
          σ.vars "input.remaining" =
            (bitWords bits).length ∧
          σ.vars "input.valid" = 1) ∧
          σ.out = σ.out from
          ⟨⟨hrep, hinp, hremaining, hvalid⟩, rfl⟩)
  | succ count ih =>
      intro σ ⟨hrep, hinp, hremaining,
        hvalid, hbounded⟩
      have hTwo : 2 ≤ 2 ^ (bits.length + 1) := by
        have hPositive : 0 < 2 ^ bits.length := by positivity
        rw [pow_succ]
        omega
      have hSmall : 2 < B := hTwo.trans_lt hB
      have hiB : i < B := by omega
      let υ := σ.setVar "vec.i" i
      have hassign : Run B (.assign "vec.i" (.lit i))
          σ υ 2 := by
        simpa [υ, Expr.size] using
          (Run.assign
            (evalB_lit (B := B) (σ := σ) hiB))
      have hrepυ : Represents a prices υ := by
        simpa [υ, Represents] using hrep
      have hinpυ : υ.inp = bitWords bits := by
        simpa [υ] using hinp
      have hremainingυ : υ.vars "input.remaining" =
          (bitWords bits).length := by
        simpa [υ, Env.setVar] using hremaining
      have hvalidυ : υ.vars "input.valid" = 1 := by
        simpa [υ, Env.setVar] using hvalid
      cases hfirst :
          FairDivision.FE.parseRationalEntryPrefix bits with
      | none =>
          obtain ⟨θ, hread, hinpθ,
            hremainingθ, hvalidθ, houtθ⟩ :=
            rejectedEntryRAM_spec B bits hB hfirst
              υ ⟨hinpυ, hremainingυ, hvalidυ,
                hassign.inpBounded hbounded⟩
          have hcond :
              (Cond.eq (.var "input.valid") (.lit 1)).evalB B θ =
                some false := by
            simpa [hvalidθ] using
              (evalB_condEq
                (evalB_var (B := B) (σ := θ)
                  (x := "input.valid") (by
                    rw [hvalidθ]
                    omega))
                (evalB_lit (B := B) (σ := θ)
                  (by omega : 1 < B)))
          have hskip : Run B (.skip : Com) θ θ 1 :=
            Run.skip
          have hbranch := Run.ite_false
            (c := .seq (finishAndStorePrice a)
              (guardedReadPrices a (i + 1) count))
            hcond hskip
          have hrun : Run B
              (guardedReadPrices a i (count + 1))
              σ θ (200 * bits.length +
                300 * (count + 1) + 5) := by
            simpa [guardedReadPrices] using
              (hassign.seq (hread.seq hbranch)).mono
                (by simp only [Cond.size, Expr.size]; omega)
          refine ⟨θ, hrun, ?_⟩
          simpa [decodeEntryTrace, hfirst]
            using (show (θ.inp = [] ∧
              θ.vars "input.remaining" = 0 ∧
              θ.vars "input.valid" = 0) ∧
              θ.out = σ.out from
              ⟨⟨hinpθ, hremainingθ, hvalidθ⟩,
                by rw [houtθ, hassign.out_eq (by simp [Com.NoWrite])]⟩)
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
          obtain ⟨θ, hread, hinpθ, hremainingθ,
            hvalidθ, hnumθ, hdenθ, houtθ⟩ :=
            readRationalEntrySymbols_spec B symbols tail
              (by omega) hentryLen htracks
              υ ⟨by simpa [hframed] using hinpυ,
                by simpa [hframed] using hremainingυ,
                hvalidυ, hassign.inpBounded hbounded⟩
          have hrepθ : Represents a prices θ := by
            have harr : θ.arrs = υ.arrs :=
              hread.frame_arrs_eqOn (by decide)
            simpa [Represents, harr] using hrepυ
          have hindexθ : θ.vars "vec.i" = i := by
            rw [hread.frame_var "vec.i" (by decide)]
            simp [υ]
          have hi : i < prices.length := by omega
          obtain ⟨ρ, hstore, hstored, hinpρ,
            hremainingρ, hvalidρ, houtρ⟩ :=
            finishAndStorePrice_spec B i a prices
              symbols hi hiB (by omega) htracks
              θ ⟨hrepθ, hindexθ, hnumθ, hdenθ⟩
          have htailPower : 2 ^ (tail.length + 1) < B := by
            have hlen : tail.length ≤ bits.length := by
              rw [hframed, framedEntryBits_length]
              omega
            exact (Nat.pow_le_pow_right
              (by decide : 0 < 2) (by omega)).trans_lt hB
          have hspaceTail : i + 1 + count ≤
              (prices.set i
                (decodeRationalSymbolsDirect symbols)).length := by
            simp only [List.length_set]
            omega
          obtain ⟨τ, htailRun, htailResult,
            houtτ⟩ :=
            ih (i + 1)
              (prices.set i
                (decodeRationalSymbolsDirect symbols))
              tail htailPower
              (by simpa using hpricesB)
              hspaceTail ρ
              ⟨hstored, hinpρ.trans hinpθ,
                by rw [hremainingρ]; exact hremainingθ,
                by rw [hvalidρ]; exact hvalidθ,
                hstore.inpBounded
                  (hread.inpBounded
                    (hassign.inpBounded hbounded))⟩
          have hcond :
              (Cond.eq (.var "input.valid") (.lit 1)).evalB B θ =
                some true := by
            simpa [hvalidθ] using
              (evalB_condEq
                (evalB_var (B := B) (σ := θ)
                  (x := "input.valid") (by
                    rw [hvalidθ]
                    omega))
                (evalB_lit (B := B) (σ := θ)
                  (by omega : 1 < B)))
          have hbranch := Run.ite_true
            (d := (.skip : Com)) hcond
            (hstore.seq htailRun)
          have hdenSize :
              (entryDenominatorCode symbols).size ≤
                symbols.length + 1 := by
            have hcode := decodeNaturalBits_lt_pow
              (symbols.filterMap Sum.getRight?)
            have hsize := Nat.size_le.2 hcode
            exact hsize.trans (by
              have hfilter := filterRight_length_le symbols
              omega)
          have hrun : Run B
              (guardedReadPrices a i (count + 1))
              σ τ (200 * bits.length +
                300 * (count + 1) + 5) := by
            have hlen : symbols.length + tail.length ≤
                bits.length := by
              rw [hframed, framedEntryBits_length]
              omega
            simpa [guardedReadPrices] using
              (hassign.seq (hread.seq hbranch)).mono
                (by simp only [Cond.size, Expr.size]; omega)
          refine ⟨τ, hrun, ?_⟩
          constructor
          · cases htail : decodeEntryTrace count tail <;>
              simpa [decodeEntryTrace, hfirst, htail,
                overwritePrices] using htailResult
          · rw [houtτ, houtρ, houtθ,
              hassign.out_eq (by simp [Com.NoWrite])]

end HZGuardedPricesRAM
end FairDivision.FE.Hardness
