import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedEntryRegistersRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessCopiedIntegerWriterBounds
import Mathlib.Tactic

/-!
# Direct public entry emission from copied-market category registers

This is the shorter physical output route: compute one integer entry's
canonical sign and magnitude from the finite category, then invoke the
verified generic rational-entry writer. The outer market traversal must
still compute categories and row indices from the source word.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExpandedTagEntryEmitterRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open LiteralBitEmitterRAM

/-- A uniform bit-length ruler for one fixed-scale integer entry. -/
def entryRuler (T : ℕ) : ℕ := Nat.size (8 * T + 1) + 1

/-- The goods branch writes exactly one public rational-entry code. -/
def emitGoodsEntry : Com :=
  .seq ExpandedEntryRegistersRAM.setGoodsFields
    RationalEntryWriterRAM.emitRationalEntry

/-- The chores branch writes exactly one public rational-entry code
for the negative utility, not the positive cost. -/
def emitChoresEntry : Com :=
  .seq ExpandedEntryRegistersRAM.setChoresFields
    RationalEntryWriterRAM.emitRationalEntry

private theorem entrySize_le_ruler
    (T B : ℕ) (q : ℚ)
    (hmag : q.num.natAbs ≤ 4 * T)
    (hden : q.den = 1) :
    (Equiv.intEquivNat q.num).size + q.den.size ≤
      entryRuler T := by
  have hcode : Equiv.intEquivNat q.num ≤ 8 * T + 1 :=
    (FairDivision.FE.intEquivNat_le_twice_natAbs q.num).trans
      (by omega)
  have hsize := Nat.size_le_size hcode
  simpa [entryRuler, hden] using
    (Nat.add_le_add_right hsize 1)

/-- Exact output and constant-in-the-market per-entry cost for goods. -/
theorem emitGoodsEntry_spec
    (B T tag r : ℕ)
    (hcap : 8 * T + 3 < B) (hT : 0 < T)
    (htag : tag ≤ 2) (hr : r ≤ 2 * T) :
    let q : ℚ := expandedGoodsTagMagnitude T tag r
    Spec B
      (fun σ =>
        σ.vars "copy.T" = T ∧
        σ.vars "copy.tag" = tag ∧
        σ.vars "copy.r" = r)
      emitGoodsEntry
      (fun σ τ =>
        τ.out = σ.out ++
          bitWords (FairDivision.FE.rationalEntryBits q))
      (42 + 23 * entryRuler T) := by
  dsimp only
  intro σ hσ
  let mag := expandedGoodsTagMagnitude T tag r
  let q : ℚ := mag
  obtain ⟨υ, hfieldsRun, hs, hn, hd, _, hout⟩ :=
    ExpandedEntryRegistersRAM.setGoodsFields_spec
      B T tag r hcap hT htag hr σ hσ
  have hcanonical : rationalSign q = 0 ∧
      q.num.natAbs = mag ∧ q.den = 1 := by
    simpa only [q, mag] using
      expandedGoodsTag_canonicalTriple T tag r
  have hwriterPre :
      υ.vars "rat.s" = rationalSign q ∧
      υ.vars "rat.n" = q.num.natAbs ∧
      υ.vars "rat.d" = q.den := by
    rcases hcanonical with ⟨hsgn, hnum, hden⟩
    exact ⟨hs.trans hsgn.symm,
      hn.trans hnum.symm, hd.trans hden.symm⟩
  have hmagBound : mag ≤ 4 * T :=
    (expandedTagMagnitudes_le_fourT T tag r hr).1
  have hnumB : 2 * q.num.natAbs + 1 < B := by
    rw [hcanonical.2.1]
    omega
  have hdenB : q.den < B := by
    rw [hcanonical.2.2]
    omega
  obtain ⟨τ, hentryRun, hentryOut⟩ :=
    RationalEntryWriterRAM.emitRationalEntry_spec
      B q (by omega : 2 < B) hnumB hdenB υ hwriterPre
  have hsize := entrySize_le_ruler T B q
    (by rw [hcanonical.2.1]; exact hmagBound)
    hcanonical.2.2
  refine ⟨τ, ?_, ?_⟩
  · simpa [emitGoodsEntry] using
      (hfieldsRun.seq hentryRun).mono (by omega)
  · simpa only [hout] using hentryOut

/-- Exact output and the same uniform cost for chores. -/
theorem emitChoresEntry_spec
    (B T tag r : ℕ)
    (hcap : 8 * T + 3 < B) (hT : 0 < T)
    (htag : tag ≤ 2) (hr : r ≤ 2 * T) :
    let q : ℚ := -(expandedChoresTagMagnitude T tag r : ℕ)
    Spec B
      (fun σ =>
        σ.vars "copy.T" = T ∧
        σ.vars "copy.tag" = tag ∧
        σ.vars "copy.r" = r)
      emitChoresEntry
      (fun σ τ =>
        τ.out = σ.out ++
          bitWords (FairDivision.FE.rationalEntryBits q))
      (42 + 23 * entryRuler T) := by
  dsimp only
  intro σ hσ
  let mag := expandedChoresTagMagnitude T tag r
  let q : ℚ := -(mag : ℕ)
  obtain ⟨υ, hfieldsRun, hs, hn, hd, _, hout⟩ :=
    ExpandedEntryRegistersRAM.setChoresFields_spec
      B T tag r hcap hT htag hr σ hσ
  have hcanonical : rationalSign q = 1 ∧
      q.num.natAbs = mag ∧ q.den = 1 := by
    simpa only [q, mag] using
      expandedChoresTag_canonicalTriple T tag r hT hr
  have hwriterPre :
      υ.vars "rat.s" = rationalSign q ∧
      υ.vars "rat.n" = q.num.natAbs ∧
      υ.vars "rat.d" = q.den := by
    rcases hcanonical with ⟨hsgn, hnum, hden⟩
    exact ⟨hs.trans hsgn.symm,
      hn.trans hnum.symm, hd.trans hden.symm⟩
  have hmagBound : mag ≤ 4 * T :=
    (expandedTagMagnitudes_le_fourT T tag r hr).2
  have hnumB : 2 * q.num.natAbs + 1 < B := by
    rw [hcanonical.2.1]
    omega
  have hdenB : q.den < B := by
    rw [hcanonical.2.2]
    omega
  obtain ⟨τ, hentryRun, hentryOut⟩ :=
    RationalEntryWriterRAM.emitRationalEntry_spec
      B q (by omega : 2 < B) hnumB hdenB υ hwriterPre
  have hsize := entrySize_le_ruler T B q
    (by rw [hcanonical.2.1]; exact hmagBound)
    hcanonical.2.2
  refine ⟨τ, ?_, ?_⟩
  · simpa [emitChoresEntry] using
      (hfieldsRun.seq hentryRun).mono (by omega)
  · simpa only [hout] using hentryOut

end ExpandedTagEntryEmitterRAM
end FairDivision.FE.Hardness
