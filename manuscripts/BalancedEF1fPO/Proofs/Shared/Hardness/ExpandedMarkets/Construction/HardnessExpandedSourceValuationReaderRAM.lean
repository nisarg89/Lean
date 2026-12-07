import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedSourceValuationPrepareRAM
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerRawRationalTableDynamicCanonicalRAM
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerRawRationalTableFlatten
import Lax109476Proofs.RamZeroArray
import Mathlib.Tactic

/-!
# Fixed parser for a framed square FE source valuation table

The source tape is parsed in three stages: its physical length and
square dimensions, a zeroed canonical rational array, and the shared
fixed rational-entry reader. It leaves the exact row-major valuations
in `fe.v` for the finite-tag projection.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExpandedSourceValuationReaderRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open LiteralBitEmitterRAM
open ExpandedSourceHeadersRAM
open ExpandedSourceValuationPrepareRAM
open FairDivision.FE.SpernerRawGridDimensionHeadersRAM
open FairDivision.FE.SpernerRawRationalTableDynamicRAM
open FairDivision.FE.SpernerRawRationalTableDynamicCanonicalRAM

/-- One source-independent program for all square valuation files. -/
def readSquareSourceValuations : Com :=
  .seq prepareSquareSourceValuations
    (.seq (Lax109476Proofs.RamZeroArray.zeroRationalArray "fe.v")
      readTableDynamic)

set_option maxHeartbeats 2000000 in
/-- The physical source reader produces exactly the public table's
row-major rationals. The finite projection is a separate fixed scan. -/
theorem readSquareSourceValuations_spec
    (B : ℕ) {n : ℕ}
    (u : Fin n → Fin n → ℚ)
    (hOuter : 2 ^
      (Nat.size (FairDivision.FE.rationalInstanceBits u).length + 1) < B)
    (hN : 2 ^ (Nat.size n + 1) < B)
    (hB : 2 < B) (hnB : n < B)
    (hbodyB : (FairDivision.FE.rationalInstanceBits u).length < B)
    (hnWidthB : n.size < B)
    (hnHeaderB : 2 * n.size + 1 < B)
    (hheadersB : 2 * (2 * n.size + 1) < B)
    (hcountB : n * n < B)
    (htableB : (FairDivision.FE.rationalTableBits u).length < B)
    (hTableWord :
      2 ^ ((FairDivision.FE.rationalTableBits u).length + 1) < B) :
    Spec B
      (fun σ =>
        (σ.arrs "fe.v.s").length = n * n ∧
        (σ.arrs "fe.v.n").length = n * n ∧
        (σ.arrs "fe.v.d").length = n * n ∧
        σ.inp = bitWords (framedSquareSourceBits u []) ∧
        σ.InpBounded B)
      readSquareSourceValuations
      (fun σ τ =>
        Represents "fe.v"
          (FairDivision.FE.rationalTableEntries u) τ ∧
        τ.vars "fe.n" = n ∧
        τ.vars "fe.m" = n ∧
        τ.vars "raw.entryCount" = n * n ∧
        τ.vars "vec.n" = n * n ∧
        τ.inp = [] ∧
        τ.vars "input.remaining" = 0 ∧
        τ.vars "input.valid" = 1 ∧
        τ.out = σ.out ∧ τ.InpBounded B)
      (((headerCost (FairDivision.FE.rationalInstanceBits u).length +
        2 + headerCost n + 2 + headerCost n + 2) +
        (24 * n.size + 100) + 4) +
        (33 * (n * n) + 18) +
        ((136 * (FairDivision.FE.rationalTableBits u).length +
          143) * (n * n) + 6)) := by
  intro σ ⟨hs, hn, hd, hinp, hbounded⟩
  obtain ⟨υ, hprep, hfeN, hfeM,
    hcount, hvecN, htableInput,
    hremaining, hvalid, houtυ⟩ :=
    (prepareSquareSourceValuations_spec B u
      hOuter hN hB hnB hbodyB hnWidthB
      hnHeaderB hheadersB hcountB htableB)
      σ hinp
  have hsυ : (υ.arrs "fe.v.s").length = n * n := by
    rw [hprep.frame_arr "fe.v.s" (by decide)]
    exact hs
  have hnυ : (υ.arrs "fe.v.n").length = n * n := by
    rw [hprep.frame_arr "fe.v.n" (by decide)]
    exact hn
  have hdυ : (υ.arrs "fe.v.d").length = n * n := by
    rw [hprep.frame_arr "fe.v.d" (by decide)]
    exact hd
  obtain ⟨θ, hzero, hzeroRep, hvecNθ, _⟩ :=
    (Lax109476Proofs.RamZeroArray.zeroRationalArray_spec
      B (n * n) "fe.v" hcountB (by omega))
      υ ⟨hsυ, hnυ, hdυ, hvecN⟩
  have htableInputθ : θ.inp =
      bitWords (FairDivision.FE.rationalTableBits u ++ []) := by
    rw [hzero.frame_inp (by decide)]
    simpa using htableInput
  have hremainingθ : θ.vars "input.remaining" =
      (bitWords (FairDivision.FE.rationalTableBits u ++ [])).length := by
    rw [hzero.frame_var "input.remaining" (by decide)]
    simpa [bitWords] using hremaining
  have hvalidθ : θ.vars "input.valid" = 1 := by
    rw [hzero.frame_var "input.valid" (by decide)]
    exact hvalid
  have hcountθ : θ.vars "raw.entryCount" = n * n := by
    rw [hzero.frame_var "raw.entryCount" (by decide)]
    exact hcount
  obtain ⟨τ, htableRun, htableRep, _, _,
    htailInput, htailRemaining, hvalidτ, houtτ⟩ :=
    (readTableDynamic_canonical_spec B u []
      (by simpa using hTableWord) hcountB)
      θ ⟨hzeroRep, hcountθ, htableInputθ,
        hremainingθ, hvalidθ,
        (hzero.inpBounded (hprep.inpBounded hbounded))⟩
  have hfeNτ : τ.vars "fe.n" = n := by
    rw [htableRun.frame_var "fe.n" (by decide),
      hzero.frame_var "fe.n" (by decide)]
    exact hfeN
  have hfeMτ : τ.vars "fe.m" = n := by
    rw [htableRun.frame_var "fe.m" (by decide),
      hzero.frame_var "fe.m" (by decide)]
    exact hfeM
  have hcountτ : τ.vars "raw.entryCount" = n * n := by
    rw [htableRun.frame_var "raw.entryCount" (by decide),
      hzero.frame_var "raw.entryCount" (by decide)]
    exact hcount
  have hvecNτ : τ.vars "vec.n" = n * n := by
    rw [htableRun.frame_var "vec.n" (by decide)]
    exact hvecNθ
  have hRun := hprep.seq (hzero.seq htableRun)
  refine ⟨τ, ?_, htableRep, hfeNτ, hfeMτ,
    hcountτ, hvecNτ, ?_, ?_, hvalidτ,
    ?_, ?_⟩
  · simpa only [readSquareSourceValuations] using
      hRun.mono (K' :=
        (((headerCost (FairDivision.FE.rationalInstanceBits u).length +
          2 + headerCost n + 2 + headerCost n + 2) +
          (24 * n.size + 100) + 4) +
          (33 * (n * n) + 18) +
          ((136 * (FairDivision.FE.rationalTableBits u).length +
            143) * (n * n) + 6)))
        (by simp only [List.append_nil]; omega)
  · simpa [bitWords] using htailInput
  · simpa [bitWords] using htailRemaining
  · calc
      τ.out = θ.out := houtτ
      _ = υ.out := hzero.out_eq (by decide)
      _ = σ.out := houtυ
  · exact hRun.inpBounded hbounded

#print axioms readSquareSourceValuations_spec

end ExpandedSourceValuationReaderRAM
end FairDivision.FE.Hardness
