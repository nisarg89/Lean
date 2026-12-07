import ArithmeticPrograms.Rational.RationalEntryFraming
import FairDivision.Markets.HyllandZeckhauser.Encoding.Trace.HardnessHZEntryTrace

/-!
# Costed traversal of all accepted HZ price entries

For a successful answer word, the source trace supplies a list of framed
symbol streams. This program visits them in order, reading one rational,
canonicalizing it, and storing it at the next price index. Its theorem keeps
an exact functional account of the partially overwritten array and sums the
per-entry costs. The allocation prefix uses the read-and-discard companion
program below.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZPriceTableRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open LiteralBitEmitterRAM
open HZTaggedEntryLoopRAM HZTaggedSymbolInputRAM
open HZPriceEntryRAM

/-- Concrete concatenation of the already parsed rational-entry blocks. -/
def entryBlocksBits (symbols : List (List (Bool ⊕ Bool))) :
    List Bool :=
  symbols.flatMap (fun s => framedEntryBits s [])

/-- The final price array after writing a list of entries at consecutive
indices. This exact functional description avoids any assumption that the
initial array is all zero; that initialization is discharged separately. -/
def overwritePrices (prices : List ℚ) (i : ℕ) :
    List ℚ → List ℚ
  | [] => prices
  | q :: rest => overwritePrices (prices.set i q) (i + 1) rest

/-- The program is unrolled over the public number of price entries. Its
source size is linear in that count; each entry reader itself contains a
bounded while loop over its tagged symbols. -/
def readPriceEntries (a : String) (i : ℕ) : ℕ → Com
  | 0 => .skip
  | count + 1 =>
      .seq (.assign "vec.i" (.lit i))
        (.seq (readAndStorePrice a)
          (readPriceEntries a (i + 1) count))

/-- Exact additive allowance, with the imported Euclidean normalization
cost measured by each raw denominator's binary length. -/
def priceEntriesBudget :
    List (List (Bool ⊕ Bool)) → ℕ
  | [] => 1
  | symbols :: rest =>
      2 + (100 * symbols.length +
        36 * (entryDenominatorCode symbols).size + 99) +
        priceEntriesBudget rest

/-- A whole-answer exponential word bound also bounds every framed
entry and each of its two binary tracks. -/
theorem entryBoundsOfWholeWord
    (B : ℕ) (symbols : List (Bool ⊕ Bool))
    (tail : List Bool)
    (hB : 2 ^ ((framedEntryBits symbols tail).length + 1) < B) :
    (bitWords (framedEntryBits symbols tail)).length < B ∧
    2 ^ (symbols.length + 1) < B := by
  have hlen := framedEntryBits_length symbols tail
  have hword :
      (framedEntryBits symbols tail).length < B := by
    exact (Nat.lt_two_pow_self (n := _)).trans
      ((Nat.pow_le_pow_right (by decide)
        (Nat.le_succ _)).trans_lt hB)
  have hsymbols :
      symbols.length ≤
        (framedEntryBits symbols tail).length := by omega
  have hpower := Nat.pow_le_pow_right
    (by decide : 0 < 2)
    (show symbols.length + 1 ≤
      (framedEntryBits symbols tail).length + 1 by omega)
  exact ⟨by simpa [bitWords] using hword,
    hpower.trans_lt hB⟩

/-- Full accepted-price traversal. The result is the exact sequentially
overwritten rational array, with the untouched suffix of the input tape. -/
theorem readPriceEntries_spec
    (B i : ℕ) (a : String) (prices : List ℚ)
    (symbols : List (List (Bool ⊕ Bool)))
    (tail : List Bool)
    (hB : 2 ^ ((entryBlocksBits symbols ++ tail).length + 1) < B)
    (hpricesB : prices.length < B)
    (hspace : i + symbols.length ≤ prices.length) :
    Spec B
      (fun σ =>
        Represents a prices σ ∧
        σ.inp = bitWords (entryBlocksBits symbols ++ tail) ∧
        σ.vars "input.remaining" =
          (bitWords (entryBlocksBits symbols ++ tail)).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      (readPriceEntries a i symbols.length)
      (fun σ τ =>
        Represents a
          (overwritePrices prices i
            (symbols.map decodeRationalSymbolsDirect)) τ ∧
        τ.inp = bitWords tail ∧
        τ.vars "input.remaining" = (bitWords tail).length ∧
        τ.vars "input.valid" = 1 ∧
        τ.out = σ.out)
      (priceEntriesBudget symbols) := by
  induction symbols generalizing i prices with
  | nil =>
      intro σ ⟨hrep, hinp, hremaining,
        hvalid, _⟩
      refine ⟨σ, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · simpa [readPriceEntries, priceEntriesBudget] using
          (Run.skip (B := B) (σ := σ))
      · simpa [overwritePrices] using hrep
      · simpa [entryBlocksBits] using hinp
      · simpa [entryBlocksBits] using hremaining
      · exact hvalid
  | cons head rest ih =>
      intro σ ⟨hrep, hinp, hremaining,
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
      have hiB : i < B := by omega
      have hiPrices : i < prices.length := by
        have hnonempty : 0 < (head :: rest).length := by simp
        omega
      have hBsmall : 2 < B := by
        have hpow : 2 ≤
            2 ^ ((framedEntryBits head restBits).length + 1) := by
          simpa using Nat.pow_le_pow_right (by decide : 0 < 2)
            (show 1 ≤ (framedEntryBits head restBits).length + 1 by omega)
        omega
      let υ := σ.setVar "vec.i" i
      have hassign : Run B
          (.assign "vec.i" (.lit i)) σ υ 2 := by
        simpa [υ, Expr.size] using
          (Run.assign
            (evalB_lit (B := B) (σ := σ) hiB))
      have hrepυ : Represents a prices υ := by
        simpa [υ, Represents] using hrep
      have hinputυ : υ.inp =
          bitWords (framedEntryBits head restBits) := by
        simpa [υ, hbits] using hinp
      have hremainingυ : υ.vars "input.remaining" =
          (bitWords (framedEntryBits head restBits)).length := by
        simpa [υ, hbits, Env.setVar] using hremaining
      have hvalidυ : υ.vars "input.valid" = 1 := by
        simpa [υ, Env.setVar] using hvalid
      obtain ⟨θ, hread, hstored, hindexθ,
        hinpθ, hremainingθ, hvalidθ, houtθ⟩ :=
        readAndStorePrice_spec B i a prices
          head restBits hiPrices hiB
          hBsmall hentryB htracksB
          υ ⟨hrepυ, by simp [υ], hinputυ,
            hremainingυ, hvalidυ,
            hassign.inpBounded hbounded⟩
      have htailLength : restBits.length ≤
          (framedEntryBits head restBits).length := by
        rw [framedEntryBits_length]
        omega
      have htailPow :
          2 ^ (restBits.length + 1) < B :=
        (Nat.pow_le_pow_right (by decide)
          (by omega)).trans_lt hwordBound
      have hspaceTail : i + 1 + rest.length ≤
          (prices.set i
            (decodeRationalSymbolsDirect head)).length := by
        simp only [List.length_set]
        simp only [List.length_cons] at hspace
        omega
      obtain ⟨τ, htail, hfinalRep, hfinalInp,
        hfinalRemaining, hfinalValid,
        hfinalOut⟩ :=
        ih (i + 1)
          (prices.set i
            (decodeRationalSymbolsDirect head))
          (by simpa [restBits] using htailPow)
          (by simpa using hpricesB)
          hspaceTail θ
          ⟨hstored, by simpa [restBits] using hinpθ,
            by simpa [restBits] using hremainingθ,
            hvalidθ, hread.inpBounded
              (hassign.inpBounded hbounded)⟩
      have hrun : Run B
          (readPriceEntries a i (head :: rest).length)
          σ τ (priceEntriesBudget (head :: rest)) := by
        simpa [readPriceEntries, priceEntriesBudget,
          Nat.add_assoc] using
          hassign.seq (hread.seq htail)
      refine ⟨τ, hrun, ?_, hfinalInp,
        hfinalRemaining, hfinalValid, ?_⟩
      · simpa [overwritePrices] using hfinalRep
      · rw [hfinalOut, houtθ]
        exact hassign.out_eq (by simp [Com.NoWrite])


/-- Replacing the cell immediately after a prefix changes precisely the
first cell of the appended suffix. -/
private theorem set_append_boundary
    («prefix» rest : List ℚ) (old q : ℚ) :
    («prefix» ++ old :: rest).set «prefix».length q =
      «prefix» ++ q :: rest := by
  induction «prefix» with
  | nil => rfl
  | cons x xs ih =>
      simpa [List.set, ih]

/-- Sequentially writing a complete list into an equally long initialized
zero suffix leaves exactly the decoded list. -/
theorem overwritePrices_zeroSuffix
    («prefix» decoded : List ℚ) :
    overwritePrices
      («prefix» ++ List.replicate decoded.length 0)
      «prefix».length decoded =
      «prefix» ++ decoded := by
  induction decoded generalizing «prefix» with
  | nil => simp [overwritePrices]
  | cons q rest ih =>
      have hset :
          («prefix» ++ 0 :: List.replicate rest.length 0).set
            «prefix».length q =
          («prefix» ++ [q]) ++ List.replicate rest.length 0 := by
        rw [set_append_boundary]
        simp [List.append_assoc]
      calc
        overwritePrices
            («prefix» ++ List.replicate (q :: rest).length 0)
            «prefix».length (q :: rest) =
          overwritePrices
            ((«prefix» ++ [q]) ++
              List.replicate rest.length 0)
            («prefix».length + 1) rest := by
              simp [overwritePrices, hset, List.replicate_succ]
        _ = («prefix» ++ [q]) ++ rest := by
          simpa [List.length_append] using
            ih («prefix» ++ [q])
        _ = «prefix» ++ q :: rest := by
          simp [List.append_assoc]

/-- The price-table output for a zeroed array is exactly the rational list
from the accepted answer trace. -/
theorem overwritePrices_zeroArray
    (decoded : List ℚ) :
    overwritePrices
      (List.replicate decoded.length 0)
      0 decoded = decoded := by
  simpa using overwritePrices_zeroSuffix [] decoded

end HZPriceTableRAM
end FairDivision.FE.Hardness
