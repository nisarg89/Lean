import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedSourceValuationReaderRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedSourceTagArrayLoopRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedSourceTagListBridge
import Lax109476Proofs.RamZeroArray
import Mathlib.Tactic

/-!
# Public square-source word to the finite tag array

This fixed program parses the framed source table, initializes the
natural category array, classifies all represented rationals, and
stores the source population size. The resulting tag array is the
input to both expanded-market instance writers.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExpandedSourceTagsFromWordRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open LiteralBitEmitterRAM
open ExpandedSourceHeadersRAM
open ExpandedSourceValuationReaderRAM
open FairDivision.FE.SpernerRawGridDimensionHeadersRAM
open ExpandedSourceTagArrayLoopRAM

/-- The source word is decoded once, before either goods or chores
expanded-instance output is generated. -/
def readSourceTagArray : Com :=
  .seq readSquareSourceValuations
    (.seq (Lax109476Proofs.RamZeroArray.fillConstant
      "source.tags" 0)
      (.seq buildSourceTagArray
        (.assign "copy.n" (.var "fe.n"))))

private theorem source_entry_promise
    {n : ℕ} (u : Fin n → Fin n → ℚ)
    (hu : ∀ i h, u i h = 0 ∨ u i h = 1 / 2 ∨
      u i h = 1) :
    ∀ q ∈ FairDivision.FE.rationalTableEntries u,
      q = 0 ∨ q = 1 / 2 ∨ q = 1 := by
  intro q hq
  rw [FairDivision.FE.rationalTableEntries_eq_ofFn] at hq
  obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hq
  exact hu (finProdFinEquiv.symm p).1
    (finProdFinEquiv.symm p).2

private theorem source_entry_magnitude_bound
    {n : ℕ} (u : Fin n → Fin n → ℚ)
    (hu : ∀ i h, u i h = 0 ∨ u i h = 1 / 2 ∨
      u i h = 1)
    (B : ℕ) (hB : 2 < B) :
    (∀ q ∈ FairDivision.FE.rationalTableEntries u,
      q.num.natAbs < B) ∧
    (∀ q ∈ FairDivision.FE.rationalTableEntries u,
      q.den < B) := by
  have hp := source_entry_promise u hu
  constructor
  · intro q hq
    rcases hp q hq with hzero | hhalf | hone
    · subst q; norm_num; omega
    · subst q; norm_num; omega
    · subst q; norm_num; omega
  · intro q hq
    rcases hp q hq with hzero | hhalf | hone
    · subst q; norm_num; omega
    · subst q; norm_num; omega
    · subst q; norm_num; omega

/-- Physical parse and category projection of every promised
zero/middle/one source valuation. -/
theorem readSourceTagArray_spec
    (B : ℕ) {n : ℕ}
    (u : Fin n → Fin n → ℚ)
    (hu : ∀ i h,
      u i h = 0 ∨ u i h = 1 / 2 ∨ u i h = 1)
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
        (σ.arrs "source.tags").length = n * n ∧
        σ.inp = bitWords (framedSquareSourceBits u []) ∧
        σ.InpBounded B)
      readSourceTagArray
      (fun σ τ =>
        τ.arrs "source.tags" = rationalSourceTagArray u ∧
        τ.vars "copy.n" = n ∧
        τ.vars "raw.entryCount" = n * n ∧
        τ.vars "vec.n" = n * n ∧
        τ.inp = [] ∧ τ.out = σ.out)
      (((((headerCost
          (FairDivision.FE.rationalInstanceBits u).length +
          2 + headerCost n + 2 + headerCost n + 2) +
          (24 * n.size + 100) + 4) +
          (33 * (n * n) + 18) +
          ((136 * (FairDivision.FE.rationalTableBits u).length +
            143) * (n * n) + 6)) +
        (11 * (n * n) + 6)) +
        (38 * (n * n) + 6) + 2) := by
  intro σ ⟨hs, hn, hd, htagsLen, hinp, hbounded⟩
  let qs := FairDivision.FE.rationalTableEntries u
  obtain ⟨υ, hread, hrep, hfeN, _, hcount,
    hvecN, htail, _, _, houtυ, _⟩ :=
    (readSquareSourceValuations_spec B u
      hOuter hN hB hnB hbodyB hnWidthB
      hnHeaderB hheadersB hcountB htableB hTableWord)
      σ ⟨hs, hn, hd, hinp, hbounded⟩
  have htagsLenυ : (υ.arrs "source.tags").length =
      n * n := by
    rw [hread.frame_arr "source.tags" (by decide)]
    exact htagsLen
  obtain ⟨θ, hzero, htagsZero, hvecNθ,
    harrOther⟩ :=
    (Lax109476Proofs.RamZeroArray.fillConstant_spec
      B (n * n) 0 "source.tags" hcountB
      (by omega))
      υ ⟨htagsLenυ, hvecN⟩
  have hrepθ : Represents "fe.v" qs θ := by
    rcases hrep with ⟨hsg, hnm, hdn⟩
    exact ⟨(harrOther "fe.v.s" (by decide)).trans hsg,
      (harrOther "fe.v.n" (by decide)).trans hnm,
      (harrOther "fe.v.d" (by decide)).trans hdn⟩
  have hcountθ : θ.vars "raw.entryCount" = n * n := by
    rw [hzero.frame_var "raw.entryCount" (by decide)]
    exact hcount
  have hqsLen : qs.length = n * n :=
    FairDivision.FE.rationalTableEntries_length u
  have htagsZeroQs : θ.arrs "source.tags" =
      List.replicate qs.length 0 := by
    simpa [hqsLen] using htagsZero
  have hcountQs : θ.vars "raw.entryCount" =
      qs.length := by simpa [hqsLen] using hcountθ
  have hmags := source_entry_magnitude_bound u hu B hB
  obtain ⟨κ, htagsRun, _, htagsκ, _, houtκ⟩ :=
    (buildSourceTagArray_spec B qs
      (by simpa [hqsLen] using hcountB)
      hB hmags.1 hmags.2
      (source_entry_promise u hu))
      θ ⟨hrepθ, htagsZeroQs, hcountQs⟩
  have hfeNκ : κ.vars "fe.n" = n := by
    rw [htagsRun.frame_var "fe.n" (by decide),
      hzero.frame_var "fe.n" (by decide)]
    exact hfeN
  have hnEval : (Expr.var "fe.n").evalB B κ =
      some n := by
    simpa only [hfeNκ] using
      (evalB_var (B := B) (σ := κ) (x := "fe.n")
        (by simpa only [hfeNκ] using hnB))
  let τ := κ.setVar "copy.n" n
  have hsaveN : Run B
      (.assign "copy.n" (.var "fe.n"))
      κ τ 2 := by
    simpa [τ, Expr.size] using Run.assign hnEval
  have hcountτ : τ.vars "raw.entryCount" = n * n := by
    rw [hsaveN.frame_var "raw.entryCount" (by decide),
      htagsRun.frame_var "raw.entryCount" (by decide),
      hzero.frame_var "raw.entryCount" (by decide)]
    exact hcount
  have hvecNτ : τ.vars "vec.n" = n * n := by
    rw [hsaveN.frame_var "vec.n" (by decide),
      htagsRun.frame_var "vec.n" (by decide)]
    exact hvecNθ
  refine ⟨τ, ?_, ?_, ?_, hcountτ,
    hvecNτ, ?_, ?_⟩
  · unfold readSourceTagArray
    apply (hread.seq (hzero.seq (htagsRun.seq hsaveN))).mono
    simp only [hqsLen] <;> omega
  · simpa [τ, qs, rationalSourceTagArray_eq_map]
      using htagsκ
  · simp [τ]
  · rw [hsaveN.frame_inp (by decide),
      htagsRun.frame_inp (by decide),
      hzero.frame_inp (by decide)]
    exact htail
  · calc
      τ.out = κ.out := hsaveN.out_eq (by decide)
      _ = θ.out := houtκ
      _ = υ.out := hzero.out_eq (by decide)
      _ = σ.out := houtυ

end ExpandedSourceTagsFromWordRAM
end FairDivision.FE.Hardness
