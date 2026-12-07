import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessRationalTableBitstreamCore
import Algorithms.Complexity.WordPrograms.HardnessNatHeaderWriterRAM
import Mathlib.Tactic

/-!
# Full physical FE valuation-word writer from represented rational entries

The two dimension fields and every table entry are written by fixed IMP+
commands. The input arrays already contain the canonical reduced rational
entries in public row-major order. Expanded-market arithmetic and array
population are separate phases of the reduction.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace FramedRationalTableWriterRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open LiteralBitEmitterRAM RationalTableWriterRAM

/-- Emit the public two-dimension header and the entire represented
rational table. The caller stores dimensions and entry count in registers. -/
def emitFramedTable (a : String) : Com :=
  .seq (.assign "hdr.v" (.var "table.rows"))
    (.seq NatHeaderWriterRAM.emitNatHeader
      (.seq (.assign "hdr.v" (.var "table.cols"))
        (.seq NatHeaderWriterRAM.emitNatHeader
          (emitTablePrefix a))))

/-- Exact output and an instruction bound for a represented public FE
instance. All parameters of the RAM command are physical input registers
or represented arrays; the command contains no data-dependent Lean list. -/
theorem emitFramedTable_spec
    {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (B L : ℕ) (a : String) (qs : List ℚ)
    (hqs : qs = rowMajorRationalEntries v)
    (hB : 2 < B) (hnB : n < B) (hmB : m < B)
    (hNB : qs.length < B)
    (hfields : ∀ q ∈ qs,
      2 * q.num.natAbs + 1 < B ∧ q.den < B)
    (hsize : ∀ q ∈ qs,
      (Equiv.intEquivNat q.num).size + q.den.size ≤ L) :
    Spec B
      (fun σ =>
        Represents a qs σ ∧
        σ.vars "table.rows" = n ∧
        σ.vars "table.cols" = m ∧
        σ.vars "table.count" = qs.length)
      (emitFramedTable a)
      (fun σ τ =>
        τ.out = σ.out ++
          bitWords (FairDivision.FE.rationalInstanceBits v))
      (40 * n.size + 40 * m.size + 54 +
        (41 + 23 * L) * qs.length) := by
  intro σ ⟨harr, hrows, hcols, hcount⟩
  have hrowEval : (Expr.var "table.rows").evalB B σ = some n := by
    simpa only [hrows] using
      (evalB_var (B := B) (σ := σ) (x := "table.rows")
        (by simpa only [hrows] using hnB))
  let υ := σ.setVar "hdr.v" n
  have hrRow : Run B
      (.assign "hdr.v" (.var "table.rows")) σ υ 2 := by
    simpa [υ, Expr.size] using Run.assign hrowEval
  obtain ⟨θ, hrFirst, hfirstOut⟩ :=
    NatHeaderWriterRAM.emitNatHeader_spec B n hB hnB
      υ (by simp [υ])
  have hθcols : θ.vars "table.cols" = m := by
    rw [hrFirst.frame_var "table.cols" (by decide)]
    simpa [υ] using hcols
  have hθcount : θ.vars "table.count" = qs.length := by
    rw [hrFirst.frame_var "table.count" (by decide)]
    simpa [υ] using hcount
  have hθarr : Represents a qs θ := by
    have hframe : θ.arrs = υ.arrs := by
      funext b
      exact hrFirst.frame_arr b (by change b ∉ ([] : List String); simp)
    simpa [Represents, hframe, υ] using harr
  have hcolEval : (Expr.var "table.cols").evalB B θ = some m := by
    simpa only [hθcols] using
      (evalB_var (B := B) (σ := θ) (x := "table.cols")
        (by simpa only [hθcols] using hmB))
  let κ := θ.setVar "hdr.v" m
  have hrCol : Run B
      (.assign "hdr.v" (.var "table.cols")) θ κ 2 := by
    simpa [κ, Expr.size] using Run.assign hcolEval
  obtain ⟨afterHeaders, hrSecond, hsecondOut⟩ :=
    NatHeaderWriterRAM.emitNatHeader_spec B m hB hmB
      κ (by simp [κ])
  have hHeaderCount : afterHeaders.vars "table.count" = qs.length := by
    rw [hrSecond.frame_var "table.count" (by decide)]
    simpa [κ] using hθcount
  have hHeaderArrays : Represents a qs afterHeaders := by
    have hframe : afterHeaders.arrs = κ.arrs := by
      funext b
      exact hrSecond.frame_arr b (by change b ∉ ([] : List String); simp)
    simpa [Represents, hframe, κ] using hθarr
  obtain ⟨τ, hrBody, hbodyOut, _, _⟩ :=
    RationalTableWriterRAM.emitTablePrefix_spec
      B qs.length L a qs hB hNB (le_refl _)
      hfields hsize afterHeaders ⟨hHeaderArrays, hHeaderCount⟩
  have hword :
      bitWords (FairDivision.FE.rationalInstanceBits v) =
        bitWords (FairDivision.FE.lengthPrefixedNatBits n) ++
        bitWords (FairDivision.FE.lengthPrefixedNatBits m) ++
        tableBitWords qs := by
    calc
      bitWords (FairDivision.FE.rationalInstanceBits v) =
          bitWords (FairDivision.FE.lengthPrefixedNatBits n) ++
          bitWords (FairDivision.FE.lengthPrefixedNatBits m) ++
          bitWords (FairDivision.FE.rationalTableBits v) := by
            simp [FairDivision.FE.rationalInstanceBits,
              bitWords, List.map_append, List.append_assoc]
      _ = _ := by rw [← rowMajorRationalEntries_bitWords, hqs]
  refine ⟨τ, ?_, ?_⟩
  · simpa only [emitFramedTable] using
      (hrRow.seq (hrFirst.seq
        (hrCol.seq (hrSecond.seq hrBody)))).mono
          (K':=40*n.size+40*m.size+54+(41+23*L)*qs.length) (by omega)
  · calc
      τ.out = afterHeaders.out ++ tableBitWords qs := by
        simpa only [List.take_length] using hbodyOut
      _ = κ.out ++
          bitWords (FairDivision.FE.lengthPrefixedNatBits m) ++
          tableBitWords qs := by simpa only [hsecondOut, List.append_assoc]
      _ = υ.out ++
          bitWords (FairDivision.FE.lengthPrefixedNatBits n) ++
          bitWords (FairDivision.FE.lengthPrefixedNatBits m) ++
          tableBitWords qs := by simpa only [hfirstOut, List.append_assoc, κ, Env.setVar]
      _ = σ.out ++
          bitWords (FairDivision.FE.rationalInstanceBits v) := by
            simpa [υ, hword, List.append_assoc]

end FramedRationalTableWriterRAM
end FairDivision.FE.Hardness
