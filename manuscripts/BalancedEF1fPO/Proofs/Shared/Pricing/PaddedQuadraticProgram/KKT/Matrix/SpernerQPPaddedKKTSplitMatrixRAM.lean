import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Matrix.SpernerQPPaddedKKTUnsplitMatrixRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTSplitIndexRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTSplitSignRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTNumericSplitMatrix
import Mathlib.Tactic

/-!
# Exact split-column padded-KKT matrix selector

The fixed command decodes the positive/negative LP column, regenerates
both endpoint tables, computes the unsplit lower-bound KKT coefficient,
and changes its sign for the positive copy.  All input tables and the
active-row mask are retained through the calculation.


-/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace FairDivision.FE.SpernerQPPaddedKKTSplitMatrixRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.FE
open SpernerQPBaseRowEndpointsRAM
open SpernerQPPaddedKKTRowEndpointsRAM

private def R (q : SpernerQPPaddedKKTQuery) :=
  spernerQPPaddedKKTRowCount q.n q.m
private def S (q : SpernerQPPaddedKKTQuery) :=
  spernerQPPaddedKKTSplitCount q.n q.m
private def U (q : SpernerQPPaddedKKTQuery) :=
  SpernerQPPaddedKKTSplitIndexRAM.unsplitCount q.n q.m

/-- A numeric matrix coefficient in the upper-bound Lax orientation. -/
def selectSplitMatrix : Com :=
  .seq SpernerQPPaddedKKTSplitIndexRAM.setSplitIndex
    (.seq initializeBaseEndpoints
      (.seq initializePaddedEndpoints
        (.seq SpernerQPPaddedKKTUnsplitMatrixRAM.selectUnsplitMatrix
          SpernerQPPaddedKKTSplitSignRAM.applySplitSign)))

private theorem query_frame {B K : ℕ} {c : Com}
    {σ τ : Env} (q : SpernerQPPaddedKKTQuery)
    (hq : q.Represented σ) (hr : Run B c σ τ K)
    (hf : ∀ f ∈ ["fe.n", "fe.m", "fe.D", "fe.C"],
      f ∉ c.wvars) (ha : c.warrs = []) : q.Represented τ :=
  q.represented_frame hq hr hf (by
    intro a ha' suffix hs
    rw [ha]
    simp)

private theorem mask_frame {B K : ℕ} {c : Com}
    {σ τ : Env} (q : SpernerQPPaddedKKTQuery)
    (hmask : SpernerQPPaddedKKTMaskReadRAM.MaskRepresented q σ)
    (hr : Run B c σ τ K) (ha : c.warrs = []) :
    SpernerQPPaddedKKTMaskReadRAM.MaskRepresented q τ := by
  calc
    τ.arrs "fe.mask" = σ.arrs "fe.mask" := by
      apply hr.frame_arr
      rw [ha]
      simp
    _ = _ := hmask

/-- One entry has a uniform cost and reads only the represented query,
mask, row/column indices, and the split-column total. -/
theorem selectSplitMatrix_spec (B M : ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (row : Fin (R q)) (col : Fin (S q))
    (hRowsB : R q < B) (hSplitB : S q < B)
    (h7 : 7 < B) (hWord : 2 * M ^ 2 + 3 < B)
    (hlam : Height q.lam M)
    (hEntry : ∀ r : Fin (spernerQPRowCount q.n q.m),
      q.n + q.m +
        SpernerQPBaseRowKindRAM.baseLocal q.n q.m r.val < B) :
    Spec B
      (fun σ =>
        SpernerQPPaddedKKTMaskFlatDataBuilder.MaskedInvariant q σ ∧
        σ.vars "fe.split" = S q ∧
        σ.vars "select.row" = row.val ∧
        σ.vars "select.col" = col.val)
      selectSplitMatrix
      (fun _ τ => FractionOutput (q.matrixNumeric row.val col.val) τ)
      (max (72 * M.size + 137) 421 + 234) := by
  have h2 : 2 < B := by omega
  have hU : U q < B := by
    have hs := hSplitB
    rw [S, SpernerQPPaddedKKTSplitIndexRAM.splitCount_eq] at hs
    change 2 * U q < B at hs
    omega
  have hBaseB : spernerQPRowCount q.n q.m < B := by
    dsimp [R, spernerQPPaddedKKTRowCount] at hRowsB
    omega
  have hnB : q.n < B := by
    dsimp [R, spernerQPPaddedKKTRowCount,
      spernerQPRowCount] at hRowsB
    omega
  have hmB : q.m < B := by
    dsimp [R, spernerQPPaddedKKTRowCount,
      spernerQPRowCount] at hRowsB
    omega
  let uValue : ℕ := if col.val < U q then col.val
    else col.val - U q
  have huLt : uValue < U q := by
    have hc : col.val < spernerQPPaddedKKTSplitCount q.n q.m := col.isLt
    rw [SpernerQPPaddedKKTSplitIndexRAM.splitCount_eq] at hc
    change col.val < 2 * U q at hc
    dsimp [uValue]
    split_ifs <;> omega
  let u : Fin (U q) := ⟨uValue, huLt⟩
  intro σ ⟨⟨hq, hmask⟩, hsplit, hrow, hcol⟩
  obtain ⟨τ₁, hr₁, hcount₁, hsign₁, hcol₁, _, _⟩ :=
    (SpernerQPPaddedKKTSplitIndexRAM.setSplitIndex_spec
      B q.n q.m col h2 hSplitB) σ ⟨hsplit, hcol⟩
  have hq₁ : q.Represented τ₁ :=
    query_frame q hq hr₁
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> decide)
      (by decide)
  obtain ⟨τ₂, hr₂, hend₂, hn₂, hm₂⟩ :=
    (initializeBaseEndpoints_spec B q.n q.m
      hBaseB hnB hmB) τ₁ ⟨hq₁.1, hq₁.2.1⟩
  obtain ⟨τ₃, hr₃, hpad₃, hend₃, _, _⟩ :=
    (initializePaddedEndpoints_spec B q.n q.m
      hRowsB hnB hmB) τ₂ ⟨hend₂, hn₂, hm₂⟩
  have hrInit := hr₁.seq (hr₂.seq hr₃)
  have hq₃ : q.Represented τ₃ :=
    query_frame q hq hrInit
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> decide)
      (by decide)
  have hmask₃ : SpernerQPPaddedKKTMaskReadRAM.MaskRepresented q τ₃ :=
    mask_frame q hmask hrInit (by decide)
  have hrow₃ : τ₃.vars "select.row" = row.val :=
    (hrInit.frame_var "select.row" (by decide)).trans hrow
  have hcol₃ : τ₃.vars "base.unsplitCol" = u.val := by
    have hf := (hr₂.seq hr₃).frame_var "base.unsplitCol" (by decide)
    exact hf.trans (by
      change τ₁.vars "base.unsplitCol" =
        (if col.val < SpernerQPPaddedKKTSplitIndexRAM.unsplitCount q.n q.m then col.val
          else col.val - SpernerQPPaddedKKTSplitIndexRAM.unsplitCount q.n q.m)
      by_cases hpositive : col.val < SpernerQPPaddedKKTSplitIndexRAM.unsplitCount q.n q.m
      · rw [if_pos hpositive] at hcol₁ ⊢
        exact hcol₁
      · rw [if_neg hpositive] at hcol₁ ⊢
        exact hcol₁)
  have hsign₃ : τ₃.vars "base.positiveSplit" =
      (if col.val < U q then 1 else 0) :=
    ((hr₂.seq hr₃).frame_var "base.positiveSplit" (by decide)).trans
      (by
        change τ₁.vars "base.positiveSplit" =
          (if col.val < SpernerQPPaddedKKTSplitIndexRAM.unsplitCount q.n q.m then 1 else 0)
        by_cases hpositive : col.val < SpernerQPPaddedKKTSplitIndexRAM.unsplitCount q.n q.m
        · rw [if_pos hpositive] at hsign₁ ⊢
          exact hsign₁
        · rw [if_neg hpositive] at hsign₁ ⊢
          exact hsign₁)
  obtain ⟨τ₄, hr₄, hunsplit⟩ :=
    (SpernerQPPaddedKKTUnsplitMatrixRAM.selectUnsplitMatrix_spec
      B M q row u hRowsB hU h7 hWord hlam hEntry)
      τ₃ ⟨⟨hq₃, hmask₃⟩, hend₃, hpad₃, hrow₃,
        hcol₃⟩
  let sign := if col.val < U q then 1 else 0
  have hsign₄ : τ₄.vars "base.positiveSplit" = sign :=
    (hr₄.frame_var "base.positiveSplit" (by decide)).trans
      (by simpa only [sign] using hsign₃)
  have hs : sign ≤ 1 := by
    simp only [sign]
    split_ifs <;> omega
  obtain ⟨τ, hr₅, hout, _⟩ :=
    (SpernerQPPaddedKKTSplitSignRAM.applySplitSign_spec
      B sign (q.unsplitMatrixNumeric row.val u.val)
      (by omega) hs) τ₄ ⟨hsign₄, hunsplit⟩
  refine ⟨τ, ?_, ?_⟩
  · have hr := hr₁.seq (hr₂.seq (hr₃.seq (hr₄.seq hr₅)))
    simpa only [selectSplitMatrix] using hr.mono
      (K' := max (72 * M.size + 137) 421 + 234) (by omega)
  · have hvalue :
        (if sign = 1 then -q.unsplitMatrixNumeric row.val u.val
        else q.unsplitMatrixNumeric row.val u.val) =
        q.matrixNumeric row.val col.val := by
      simp only [sign, u, uValue]
      unfold SpernerQPPaddedKKTQuery.matrixNumeric
      change (if (if col.val < U q then 1 else 0) = 1 then
          -q.unsplitMatrixNumeric row.val
            (if col.val < U q then col.val else col.val - U q)
        else q.unsplitMatrixNumeric row.val
          (if col.val < U q then col.val else col.val - U q)) =
        (if col.val < U q then
          -q.unsplitMatrixNumeric row.val col.val
        else q.unsplitMatrixNumeric row.val (col.val - U q))
      by_cases hpositive : col.val < U q <;> simp [hpositive]
    simpa only [hvalue] using hout

end FairDivision.FE.SpernerQPPaddedKKTSplitMatrixRAM
