import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Matrix.SpernerQPPaddedKKTStationarityDiagonalRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Matrix.SpernerQPPaddedKKTTransposeMatrixRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTSplitIndexRAM
import Lax109476Proofs.RamResultNegation
import Mathlib.Tactic

/-!
# Concrete lower and upper stationarity matrix rows

A primal-coordinate column contributes the signed diagonal `Q_j`.
A multiplier column contributes the original FE coefficient in the
lower row and its negative in the upper row.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTStationarityMatrixRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.FE
open SpernerQPBaseRowEndpointsRAM
open SpernerQPPaddedKKTRowEndpointsRAM

private def V (q : SpernerQPPaddedKKTQuery) :=
  q.n + (q.m + q.n)

def lowerEntry : Com :=
  .ite (.lt (.var "base.unsplitCol") (.var "padded.V"))
    SpernerQPPaddedKKTStationarityDiagonalRAM.lowerDiagonal
    SpernerQPPaddedKKTTransposeMatrixRAM.selectTranspose

def upperEntry : Com :=
  .ite (.lt (.var "base.unsplitCol") (.var "padded.V"))
    SpernerQPPaddedKKTStationarityDiagonalRAM.upperDiagonal
    (.seq SpernerQPPaddedKKTTransposeMatrixRAM.selectTranspose
      Lax109476Proofs.RamResultNegation.negateResult)

private theorem branch_condition (B : ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (c : Fin (SpernerQPPaddedKKTSplitIndexRAM.unsplitCount
      q.n q.m)) (σ : Env)
    (hU : SpernerQPPaddedKKTSplitIndexRAM.unsplitCount
      q.n q.m < B)
    (hcol : σ.vars "base.unsplitCol" = c.val)
    (hV : σ.vars "padded.V" = V q) :
    (Cond.lt (.var "base.unsplitCol") (.var "padded.V")).evalB
      B σ = some (decide (c.val < V q)) := by
  have hcB : c.val < B := c.isLt.trans hU
  have hVB : V q < B := by
    dsimp [V, SpernerQPPaddedKKTSplitIndexRAM.unsplitCount] at hU ⊢
    omega
  have heC : (Expr.var "base.unsplitCol").evalB B σ =
      some c.val := by
    simpa only [hcol] using
      (evalB_var (B := B) (σ := σ) (x := "base.unsplitCol")
        (by rw [hcol]; exact hcB))
  have heV : (Expr.var "padded.V").evalB B σ = some (V q) := by
    simpa only [hV] using
      (evalB_var (B := B) (σ := σ) (x := "padded.V")
        (by rw [hV]; exact hVB))
  exact evalB_condLt heC heV

theorem lowerEntry_spec (B M : ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (j : Fin (V q))
    (c : Fin (SpernerQPPaddedKKTSplitIndexRAM.unsplitCount
      q.n q.m))
    (hU : SpernerQPPaddedKKTSplitIndexRAM.unsplitCount
      q.n q.m < B)
    (hRows : spernerQPRowCount q.n q.m < B)
    (h7 : 7 < B)
    (hWord : 2 * M ^ 2 + 3 < B)
    (hlam : Height q.lam M)
    (hEntry : V q ≤ c.val →
      q.n + q.m + SpernerQPBaseRowKindRAM.baseLocal
        q.n q.m (c.val - V q) < B) :
    Spec B
      (fun σ => q.Represented σ ∧ Endpoints q.n q.m σ ∧
        PaddedEndpoints q.n q.m σ ∧
        σ.vars "padded.local" = j.val ∧
        σ.vars "base.unsplitCol" = c.val)
      lowerEntry
      (fun _ τ => FractionOutput
        (if c.val < V q then
          -((if j.val = c.val then (1 : ℚ) else 0) *
            q.quadraticNumeric c.val)
        else spernerQPBaseCoefficientNumeric q.n q.m
          (c.val - V q) j.val) τ)
      (max (72 * M.size + 137) 406 + 4) := by
  have hVB : V q < B := by
    dsimp [V, SpernerQPPaddedKKTSplitIndexRAM.unsplitCount] at hU ⊢
    omega
  have hjB : j.val < B := j.isLt.trans hVB
  have hcB : c.val < B := c.isLt.trans hU
  have hDiagonalCost : 72 * M.size + 137 ≤
      max (72 * M.size + 137) 406 := le_max_left _ _
  have hTransposeCost : 406 ≤
      max (72 * M.size + 137) 406 := le_max_right _ _
  intro σ ⟨hq, hend, hpad, hlocal, hcol⟩
  have hc := branch_condition B q c σ hU hcol
    (by simpa only [V, baseVars] using hpad.1)
  by_cases hcv : c.val < V q
  · let cj : Fin (V q) := ⟨c.val, hcv⟩
    obtain ⟨τ, hr, hout⟩ :=
      (SpernerQPPaddedKKTStationarityDiagonalRAM.lowerDiagonal_spec
        B M q j cj hWord
        (by dsimp [V] at hVB; omega) hjB hcB hlam)
        σ ⟨hq, hlocal, hcol⟩
    refine ⟨τ, ?_, ?_⟩
    · simpa only [lowerEntry] using
        (Run.ite_true (by simpa [hcv] using hc) hr).mono
          (K' := max (72 * M.size + 137) 406 + 4)
          (by simp only [Cond.size, Expr.size]; omega)
    · by_cases heq : j.val = c.val
      · simpa [hcv, heq, cj] using hout
      · simpa [hcv, heq, cj] using hout
  · have hVc : V q ≤ c.val := by omega
    have hCr : c.val - V q < spernerQPRowCount q.n q.m := by
      have hc' := c.isLt
      dsimp [V, SpernerQPPaddedKKTSplitIndexRAM.unsplitCount] at *
      omega
    obtain ⟨τ, hr, hout⟩ :=
      (SpernerQPPaddedKKTTransposeMatrixRAM.selectTranspose_spec
        B q j c.val hRows h7 hcB hVB hVc hCr
        (hEntry hVc))
        σ ⟨hq, hend, hpad, hlocal, hcol⟩
    refine ⟨τ, ?_, ?_⟩
    · simpa only [lowerEntry] using
        (Run.ite_false (by simpa [hcv] using hc) hr).mono
          (K' := max (72 * M.size + 137) 406 + 4)
          (by simp only [Cond.size, Expr.size]; omega)
    · change FractionOutput
        (if c.val < V q then
          -((if j.val = c.val then (1 : ℚ) else 0) * q.quadraticNumeric c.val)
        else spernerQPBaseCoefficientNumeric q.n q.m (c.val - V q) j.val) τ
      rw [if_neg hcv]
      exact hout

theorem upperEntry_spec (B M : ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (j : Fin (V q))
    (c : Fin (SpernerQPPaddedKKTSplitIndexRAM.unsplitCount
      q.n q.m))
    (hU : SpernerQPPaddedKKTSplitIndexRAM.unsplitCount
      q.n q.m < B)
    (hRows : spernerQPRowCount q.n q.m < B)
    (h7 : 7 < B)
    (hWord : 2 * M ^ 2 + 3 < B)
    (hlam : Height q.lam M)
    (hEntry : V q ≤ c.val →
      q.n + q.m + SpernerQPBaseRowKindRAM.baseLocal
        q.n q.m (c.val - V q) < B) :
    Spec B
      (fun σ => q.Represented σ ∧ Endpoints q.n q.m σ ∧
        PaddedEndpoints q.n q.m σ ∧
        σ.vars "padded.local" = j.val ∧
        σ.vars "base.unsplitCol" = c.val)
      upperEntry
      (fun _ τ => FractionOutput
        (if c.val < V q then
          (if j.val = c.val then (1 : ℚ) else 0) *
            q.quadraticNumeric c.val
        else -spernerQPBaseCoefficientNumeric q.n q.m
          (c.val - V q) j.val) τ)
      (max (72 * M.size + 133) 410 + 4) := by
  have hVB : V q < B := by
    dsimp [V, SpernerQPPaddedKKTSplitIndexRAM.unsplitCount] at hU ⊢
    omega
  have hjB : j.val < B := j.isLt.trans hVB
  have hcB : c.val < B := c.isLt.trans hU
  have h1 : 1 < B := by omega
  have hDiagonalCost : 72 * M.size + 133 ≤
      max (72 * M.size + 133) 410 := le_max_left _ _
  have hTransposeCost : 410 ≤
      max (72 * M.size + 133) 410 := le_max_right _ _
  intro σ ⟨hq, hend, hpad, hlocal, hcol⟩
  have hc := branch_condition B q c σ hU hcol
    (by simpa only [V, baseVars] using hpad.1)
  by_cases hcv : c.val < V q
  · let cj : Fin (V q) := ⟨c.val, hcv⟩
    obtain ⟨τ, hr, hout⟩ :=
      (SpernerQPPaddedKKTStationarityDiagonalRAM.upperDiagonal_spec
        B M q j cj hWord
        (by dsimp [V] at hVB; omega) hjB hcB hlam)
        σ ⟨hq, hlocal, hcol⟩
    refine ⟨τ, ?_, ?_⟩
    · simpa only [upperEntry] using
        (Run.ite_true (by simpa [hcv] using hc) hr).mono
          (K' := max (72 * M.size + 133) 410 + 4)
          (by simp only [Cond.size, Expr.size]; omega)
    · by_cases heq : j.val = c.val
      · simpa [hcv, heq, cj] using hout
      · simpa [hcv, heq, cj] using hout
  · have hVc : V q ≤ c.val := by omega
    have hCr : c.val - V q < spernerQPRowCount q.n q.m := by
      have hc' := c.isLt
      dsimp [V, SpernerQPPaddedKKTSplitIndexRAM.unsplitCount] at *
      omega
    obtain ⟨τ₁, hr₁, hout₁⟩ :=
      (SpernerQPPaddedKKTTransposeMatrixRAM.selectTranspose_spec
        B q j c.val hRows h7 hcB hVB hVc hCr
        (hEntry hVc))
        σ ⟨hq, hend, hpad, hlocal, hcol⟩
    obtain ⟨τ, hr₂, hout⟩ :=
      (Lax109476Proofs.RamResultNegation.negateResult_spec
        B (spernerQPBaseCoefficientNumeric q.n q.m
          (c.val - V q) j.val) h1) τ₁ hout₁
    refine ⟨τ, ?_, ?_⟩
    · simpa only [upperEntry] using
        (Run.ite_false (by simpa [hcv] using hc)
          (hr₁.seq hr₂)).mono
            (K' := max (72 * M.size + 133) 410 + 4)
            (by simp only [Cond.size, Expr.size]; omega)
    · change FractionOutput
        (if c.val < V q then
          (if j.val = c.val then (1 : ℚ) else 0) * q.quadraticNumeric c.val
        else -spernerQPBaseCoefficientNumeric q.n q.m (c.val - V q) j.val) τ
      rw [if_neg hcv]
      exact hout

end FairDivision.FE.SpernerQPPaddedKKTStationarityMatrixRAM
