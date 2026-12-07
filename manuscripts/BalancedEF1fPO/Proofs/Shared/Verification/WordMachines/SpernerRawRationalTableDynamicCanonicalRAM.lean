import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerRawRationalTableDynamicRAM
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerRawRationalTableBlocks
import Mathlib.Tactic

/-!
# Canonical valuation table through one fixed IMP+ program

The source command has no dimension argument. It reads precisely
`raw.entryCount` tagged rational entries, preserving the following
point field on the input tape. The semantic output is the actual
row-major FE valuation table in canonical rational arrays.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerRawRationalTableDynamicCanonicalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open FairDivision.FE.Hardness.LiteralBitEmitterRAM
open FairDivision.FE.Hardness.HZPriceTableRAM
open SpernerRawRationalTableBlocks
open SpernerRawRationalTableDynamicRAM

/-- A single program reads all `n*m` canonical FE valuation entries.
Its literal IMP+ cost is at most quadratic in the physical table suffix. -/
theorem readTableDynamic_canonical_spec
    (B : ℕ) {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (tail : List Bool)
    (hB : 2 ^ ((rationalTableBits v ++ tail).length + 1) < B)
    (hCountB : n * m < B) :
    Spec B
      (fun σ =>
        Represents "fe.v" (List.replicate (n * m) 0) σ ∧
        σ.vars "raw.entryCount" = n * m ∧
        σ.inp = bitWords (rationalTableBits v ++ tail) ∧
        σ.vars "input.remaining" =
          (bitWords (rationalTableBits v ++ tail)).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      readTableDynamic
      (fun σ τ =>
        Represents "fe.v" (rationalTableEntries v) τ ∧
        τ.vars "vec.i" = n * m ∧
        τ.vars "raw.entryCount" = n * m ∧
        τ.inp = bitWords tail ∧
        τ.vars "input.remaining" = (bitWords tail).length ∧
        τ.vars "input.valid" = 1 ∧
        τ.out = σ.out)
      ((136 * (rationalTableBits v ++ tail).length + 143) *
        (n * m) + 6) := by
  intro σ ⟨hrep, hcount, hinp, hremaining,
    hvalid, hbounded⟩
  let υ := σ.setVar "vec.i" 0
  have hzeroB : 0 < B := by omega
  have hinit : Run B (.assign "vec.i" (.lit 0)) σ υ 2 := by
    simpa [υ, Expr.size] using
      (Run.assign (evalB_lit (B := B) (σ := σ) hzeroB))
  let symbols := tableSymbols v
  let L := (rationalTableBits v ++ tail).length
  have hrun := readTableSuffix_run B L [] symbols tail υ
    (by simpa [symbols, tableSymbols_length] using hCountB)
    (by simpa [L] using hB)
    (by simpa [symbols, L, entryBlocksBits_tableSymbols])
    (by simpa [υ, symbols, tableSymbols_length,
      Lax109476Proofs.RamRationalArrays.Represents] using hrep)
    (by simp [υ])
    (by simpa [υ, symbols, tableSymbols_length] using hcount)
    (by simpa [υ, symbols, entryBlocksBits_tableSymbols]
      using hinp)
    (by simpa [υ, symbols, entryBlocksBits_tableSymbols]
      using hremaining)
    (by simpa [υ] using hvalid)
    (hinit.inpBounded hbounded)
  obtain ⟨τ, hloop, hrepτ, hiτ, hcountτ,
    hinpτ, hremainingτ, hvalidτ, houtτ⟩ := hrun
  refine ⟨τ, ?_, ?_, ?_, ?_, hinpτ,
    hremainingτ, hvalidτ, ?_⟩
  · have hClock :
        2 + ((136 * L + 143) * symbols.length + 4) ≤
          (136 * L + 143) * symbols.length + 6 := by omega
    simpa only [readTableDynamic, symbols, tableSymbols_length, L] using
      (hinit.seq hloop).mono hClock
  · simpa [symbols, decoded_tableSymbols] using hrepτ
  · simpa [symbols, tableSymbols_length] using hiτ
  · simpa [symbols, tableSymbols_length] using hcountτ
  · rw [houtτ]
    exact hinit.out_eq (by decide)

end FairDivision.FE.SpernerRawRationalTableDynamicCanonicalRAM
