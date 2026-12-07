import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTFlatDatumBranchRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTFlatMatrixIndexRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Matrix.SpernerQPPaddedKKTSplitMatrixRAM
import Mathlib.Tactic

/-!
# Matrix branch of the flat FE KKT LP datum selector

For a flat matrix-block index, quotient and remainder recover the
padded row and split column. The concrete split-matrix command then
produces exactly the corresponding numeric program datum.


-/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace FairDivision.FE.SpernerQPPaddedKKTFlatMatrixEntryRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.FE

private def R (q : SpernerQPPaddedKKTQuery) :=
  spernerQPPaddedKKTRowCount q.n q.m
private def S (q : SpernerQPPaddedKKTQuery) :=
  spernerQPPaddedKKTSplitCount q.n q.m
private def L (q : SpernerQPPaddedKKTQuery) :=
  R q * S q + R q + S q

/-- Decode the flat matrix coordinate, then select its exact rational. -/
def selectFlatMatrixEntry : Com :=
  .seq SpernerQPPaddedKKTFlatMatrixIndexRAM.setMatrixIndex
    SpernerQPPaddedKKTSplitMatrixRAM.selectSplitMatrix

theorem selectFlatMatrixEntry_spec (B M : ℕ)
    (q : SpernerQPPaddedKKTQuery) (i : Fin (L q))
    (hKind : SpernerQPPaddedKKTFlatKindRAM.kind
      (R q) (S q) i.val = 0)
    (hFlatB : L q < B) (h7 : 7 < B)
    (hWord : 2 * M ^ 2 + 3 < B)
    (hlam : Height q.lam M)
    (hEntry : ∀ r : Fin (spernerQPRowCount q.n q.m),
      q.n + q.m +
        SpernerQPBaseRowKindRAM.baseLocal q.n q.m r.val < B) :
    Spec B
      (SpernerQPPaddedKKTFlatDatumBranchRAM.Classified q i)
      selectFlatMatrixEntry
      (fun _ τ => FractionOutput (q.numericDatum i.val) τ)
      (max (72 * M.size + 137) 421 + 254) := by
  have hMatrix : i.val < R q * S q := by
    unfold SpernerQPPaddedKKTFlatKindRAM.kind at hKind
    split_ifs at hKind <;> omega
  have hRowsB : R q < B := by
    dsimp [L] at hFlatB
    omega
  have hSplitB : S q < B := by
    dsimp [L] at hFlatB
    omega
  have hSpos : 0 < S q := by
    by_contra h
    have hzero : S q = 0 := by omega
    simp [hzero] at hMatrix
  have hRowLt : i.val / S q < R q := by
    apply (Nat.div_lt_iff_lt_mul hSpos).2
    simpa only [Nat.mul_comm] using hMatrix
  have hColLt : i.val % S q < S q := Nat.mod_lt _ hSpos
  let row : Fin (R q) := ⟨i.val / S q, hRowLt⟩
  let col : Fin (S q) := ⟨i.val % S q, hColLt⟩
  intro σ hClass
  rcases hClass with
    ⟨⟨hq, hmask⟩, hRows, hSplit, hi, hCount, _, _, _⟩
  obtain ⟨υ, hr₁, hqυ, _, hSplitυ, _, _, hrowυ,
      hcolυ, _, _⟩ :=
    (SpernerQPPaddedKKTFlatMatrixIndexRAM.setMatrixIndex_spec
      B (R q) (S q) q ⟨i.val, hMatrix⟩ hFlatB)
      σ ⟨hq, hRows, hSplit, hi, hCount⟩
  have hmaskυ : SpernerQPPaddedKKTMaskReadRAM.MaskRepresented q υ := by
    calc
      υ.arrs "fe.mask" = σ.arrs "fe.mask" :=
        hr₁.frame_arr _ (by decide)
      _ = _ := hmask
  obtain ⟨τ, hr₂, hout⟩ :=
    (SpernerQPPaddedKKTSplitMatrixRAM.selectSplitMatrix_spec
      B M q row col hRowsB hSplitB h7 hWord hlam hEntry)
      υ ⟨⟨hqυ, hmaskυ⟩, hSplitυ,
        by simpa only [row] using hrowυ,
        by simpa only [col] using hcolυ⟩
  have hdatum : q.numericDatum i.val =
      q.matrixNumeric row.val col.val := by
    change (if i.val < R q * S q then
        q.matrixNumeric (i.val / S q) (i.val % S q)
      else if i.val < R q * S q + R q then
        q.rhsNumeric (i.val - R q * S q)
      else 0) = q.matrixNumeric row.val col.val
    rw [if_pos hMatrix]
  refine ⟨τ, ?_, ?_⟩
  · have hr := hr₁.seq hr₂
    change Run B selectFlatMatrixEntry σ τ
      (20 + (max (72 * M.size + 137) 421 + 234)) at hr
    exact hr.mono (K' := max (72 * M.size + 137) 421 + 254) (by omega)
  · simpa only [hdatum] using hout
end FairDivision.FE.SpernerQPPaddedKKTFlatMatrixEntryRAM
