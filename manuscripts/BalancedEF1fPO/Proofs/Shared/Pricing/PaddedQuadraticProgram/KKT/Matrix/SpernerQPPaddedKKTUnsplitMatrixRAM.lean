import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Matrix.SpernerQPPaddedKKTMatrixByKind
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTRowKindBounds
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Matrix.SpernerQPPaddedKKTPrimalMatrixRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Matrix.SpernerQPPaddedKKTMultiplierMatrixRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Matrix.SpernerQPPaddedKKTStationarityMatrixRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Matrix.SpernerQPPaddedKKTTightMatrixRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTInactiveMatrixRAM
import Mathlib.Tactic

/-!
# Six-family exact unsplit padded-KKT matrix selector

The fixed branch tree selects the concrete primal, multiplier,
stationarity, active-tightness, and inactive-zero row producers.  The
output is still in lower-bound KKT orientation; the split-column sign
and Lax upper-bound orientation are applied by a separate final step.


-/

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace FairDivision.FE.SpernerQPPaddedKKTUnsplitMatrixRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.FE
open SpernerQPBaseRowEndpointsRAM
open SpernerQPPaddedKKTRowEndpointsRAM
open SpernerQPPaddedKKTRowKindRAM

private def V (q : SpernerQPPaddedKKTQuery) :=
  q.n + (q.m + q.n)
private def R (q : SpernerQPPaddedKKTQuery) :=
  spernerQPRowCount q.n q.m
private def U (q : SpernerQPPaddedKKTQuery) :=
  SpernerQPPaddedKKTSplitIndexRAM.unsplitCount q.n q.m

def selectByKind : Com :=
  .ite (.eq (.var "padded.kind") (.lit 0))
    SpernerQPPaddedKKTPrimalMatrixRAM.selectPrimalEntry
  (.ite (.eq (.var "padded.kind") (.lit 1))
    SpernerQPPaddedKKTMultiplierMatrixRAM.selectMultiplierEntry
  (.ite (.eq (.var "padded.kind") (.lit 2))
    SpernerQPPaddedKKTStationarityMatrixRAM.lowerEntry
  (.ite (.eq (.var "padded.kind") (.lit 3))
    SpernerQPPaddedKKTStationarityMatrixRAM.upperEntry
  (.ite (.eq (.var "padded.kind") (.lit 4))
    SpernerQPPaddedKKTTightMatrixRAM.selectTightEntry
    SpernerQPPaddedKKTInactiveMatrixRAM.selectInactiveEntry))))

def selectUnsplitMatrix : Com :=
  .seq classifyPaddedRow selectByKind

/-- The uniform base coefficient index guard is stated for every
possible original row, so transposed stationarity branches can use it. -/
theorem selectUnsplitMatrix_spec (B M : ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (row : Fin (spernerQPPaddedKKTRowCount q.n q.m))
    (col : Fin (U q))
    (hPadRows : spernerQPPaddedKKTRowCount q.n q.m < B)
    (hU : U q < B) (h7 : 7 < B)
    (hWord : 2 * M ^ 2 + 3 < B)
    (hlam : Height q.lam M)
    (hEntry : ∀ r : Fin (R q),
      q.n + q.m +
        SpernerQPBaseRowKindRAM.baseLocal q.n q.m r.val < B) :
    Spec B
      (fun σ =>
        SpernerQPPaddedKKTMaskFlatDataBuilder.MaskedInvariant q σ ∧
        Endpoints q.n q.m σ ∧ PaddedEndpoints q.n q.m σ ∧
        σ.vars "select.row" = row.val ∧
        σ.vars "base.unsplitCol" = col.val)
      selectUnsplitMatrix
      (fun _ τ => FractionOutput
        (q.unsplitMatrixNumeric row.val col.val) τ)
      (max (72 * M.size + 137) 421 + 100) := by
  have hRows : R q < B := by
    change spernerQPRowCount q.n q.m < B
    dsimp only [spernerQPPaddedKKTRowCount] at hPadRows
    omega
  have hBaseCost : 72 * M.size + 137 ≤
      max (72 * M.size + 137) 421 := le_max_left _ _
  have hTightCost : 421 ≤
      max (72 * M.size + 137) 421 := le_max_right _ _
  have hLowerCost : max (72 * M.size + 137) 406 ≤
      max (72 * M.size + 137) 421 :=
    max_le_max le_rfl (by decide)
  have hUpperCost : max (72 * M.size + 133) 410 ≤
      max (72 * M.size + 137) 421 :=
    max_le_max (by omega) (by decide)
  let k := paddedKind q.n q.m row.val
  let l := paddedLocal q.n q.m row.val
  have hkB : k < B :=
    (paddedKind_le_five _ _ _).trans_lt (by omega)
  have hlocal := SpernerQPPaddedKKTRowKindBounds.local_bounds
    q.n q.m row
  have hvalue : spernerQPPaddedKKTMatrixByKind q k l col.val =
      q.unsplitMatrixNumeric row.val col.val := by
    simpa only [k, l] using
      spernerQPPaddedKKTMatrixByKind_correct q row col.val
  intro σ ⟨⟨hq, hmask⟩, hend, hpad, hrow, hcol⟩
  obtain ⟨υ, hr₁, hendυ, hpadυ, hrowυ, hkindυ, hlocalυ⟩ :=
    (classifyPaddedRow_spec B q.n q.m row hPadRows (by omega))
      σ ⟨hend, hpad, hrow⟩
  have hqυ : q.Represented υ :=
    q.represented_frame hq hr₁
      (by
        intro f hf
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> decide)
      (by
        intro a ha suffix hs
        change a ++ suffix ∉ ([] : List String)
        simp)
  have hmaskυ : SpernerQPPaddedKKTMaskReadRAM.MaskRepresented q υ := by
    calc
      υ.arrs "fe.mask" = σ.arrs "fe.mask" :=
        hr₁.frame_arr _ (by decide)
      _ = _ := hmask
  have hcolυ : υ.vars "base.unsplitCol" = col.val :=
    (hr₁.frame_var "base.unsplitCol" (by decide)).trans hcol
  have he : (Expr.var "padded.kind").evalB B υ = some k := by
    simpa only [hkindυ] using
      (evalB_var (B := B) (σ := υ) (x := "padded.kind")
        (by rw [hkindυ]; exact hkB))
  have htrue (j : ℕ) (hj : j < B) (hkj : k = j) :
      (Cond.eq (.var "padded.kind") (.lit j)).evalB B υ =
        some true := by
    simpa [hkj] using evalB_condEq he (evalB_lit hj)
  have hfalse (j : ℕ) (hj : j < B) (hkj : k ≠ j) :
      (Cond.eq (.var "padded.kind") (.lit j)).evalB B υ =
        some false := by
    simpa [hkj] using evalB_condEq he (evalB_lit hj)
  have hTranspose : V q ≤ col.val →
      q.n + q.m + SpernerQPBaseRowKindRAM.baseLocal
        q.n q.m (col.val - V q) < B := by
    intro hVc
    have hCr : col.val - V q < R q := by
      have hc := col.isLt
      dsimp [U, V,
        SpernerQPPaddedKKTSplitIndexRAM.unsplitCount] at hc
      dsimp only [V,R] at hVc ⊢
      omega
    exact hEntry ⟨col.val - V q, hCr⟩
  by_cases hk0 : k = 0
  · let r : Fin (R q) := ⟨l, hlocal.1 hk0⟩
    obtain ⟨τ, hr₂, hout⟩ :=
      (SpernerQPPaddedKKTPrimalMatrixRAM.selectPrimalEntry_spec
        B q r col hRows hU h7 (hEntry r))
        υ ⟨hqυ, hendυ, hpadυ,
          by simpa only [r] using hlocalυ, hcolυ⟩
    refine ⟨τ, ?_, ?_⟩
    · have hr : Run B selectUnsplitMatrix σ τ _ := hr₁.seq (Run.ite_true (htrue 0 (by omega) hk0) hr₂)
      simpa only [selectUnsplitMatrix, selectByKind] using
        hr.mono (K' := max (72 * M.size + 137) 421 + 100) (by simp only [Cond.size, Expr.size] <;> omega)
    · rw [← hvalue]
      simp only [spernerQPPaddedKKTMatrixByKind,hk0,if_true]
      exact hout
  · have hc0 := hfalse 0 (by omega) hk0
    by_cases hk1 : k = 1
    · let r : Fin (R q) := ⟨l, hlocal.2.1 hk1⟩
      obtain ⟨τ, hr₂, hout⟩ :=
        (SpernerQPPaddedKKTMultiplierMatrixRAM.selectMultiplierEntry_spec
          B q r col hU (by omega))
          υ ⟨hpadυ, by simpa only [r] using hlocalυ, hcolυ⟩
      refine ⟨τ, ?_, ?_⟩
      · have hr : Run B selectUnsplitMatrix σ τ _ := hr₁.seq
          (Run.ite_false hc0 (Run.ite_true
            (htrue 1 (by omega) hk1) hr₂))
        simpa only [selectUnsplitMatrix, selectByKind] using
          hr.mono (K' := max (72 * M.size + 137) 421 + 100) (by simp only [Cond.size, Expr.size] <;> omega)
      · rw [← hvalue]
        simp only [spernerQPPaddedKKTMatrixByKind,hk0,hk1,if_true,if_false]
        exact hout
    · have hc1 := hfalse 1 (by omega) hk1
      by_cases hk2 : k = 2
      · let j : Fin (V q) := ⟨l, hlocal.2.2.1 hk2⟩
        obtain ⟨τ, hr₂, hout⟩ :=
          (SpernerQPPaddedKKTStationarityMatrixRAM.lowerEntry_spec
            B M q j col hU hRows h7 hWord hlam hTranspose)
            υ ⟨hqυ, hendυ, hpadυ,
              by simpa only [j] using hlocalυ, hcolυ⟩
        refine ⟨τ, ?_, ?_⟩
        · have hr : Run B selectUnsplitMatrix σ τ _ := hr₁.seq
            (Run.ite_false hc0 (Run.ite_false hc1
              (Run.ite_true (htrue 2 (by omega) hk2) hr₂)))
          simpa only [selectUnsplitMatrix, selectByKind] using
            hr.mono (K' := max (72 * M.size + 137) 421 + 100) (by simp only [Cond.size, Expr.size] <;> omega)
        · rw [← hvalue]
          simp only [spernerQPPaddedKKTMatrixByKind,hk0,hk1,hk2,if_true,if_false]
          change FractionOutput (if col.val < V q then -((if l=col.val then 1 else 0)*q.quadraticNumeric col.val) else spernerQPBaseCoefficientNumeric q.n q.m (col.val - V q) l) τ
          exact hout
      · have hc2 := hfalse 2 (by omega) hk2
        by_cases hk3 : k = 3
        · let j : Fin (V q) := ⟨l, hlocal.2.2.2.1 hk3⟩
          obtain ⟨τ, hr₂, hout⟩ :=
            (SpernerQPPaddedKKTStationarityMatrixRAM.upperEntry_spec
              B M q j col hU hRows h7 hWord hlam hTranspose)
              υ ⟨hqυ, hendυ, hpadυ,
                by simpa only [j] using hlocalυ, hcolυ⟩
          refine ⟨τ, ?_, ?_⟩
          · have hr : Run B selectUnsplitMatrix σ τ _ := hr₁.seq
              (Run.ite_false hc0 (Run.ite_false hc1
                (Run.ite_false hc2
                  (Run.ite_true (htrue 3 (by omega) hk3) hr₂))))
            simpa only [selectUnsplitMatrix, selectByKind] using
              hr.mono (K' := max (72 * M.size + 137) 421 + 100) (by simp only [Cond.size, Expr.size] <;> omega)
          · rw [← hvalue]
            simp only [spernerQPPaddedKKTMatrixByKind,hk0,hk1,hk2,hk3,if_true,if_false]
            change FractionOutput (if col.val < V q then ((if l=col.val then 1 else 0)*q.quadraticNumeric col.val) else -spernerQPBaseCoefficientNumeric q.n q.m (col.val - V q) l) τ
            exact hout
        · have hc3 := hfalse 3 (by omega) hk3
          by_cases hk4 : k = 4
          · let r : Fin (R q) := ⟨l, hlocal.2.2.2.2.1 hk4⟩
            obtain ⟨τ, hr₂, hout⟩ :=
              (SpernerQPPaddedKKTTightMatrixRAM.selectTightEntry_spec
                B q r col hRows hU h7 (hEntry r))
                υ ⟨⟨hqυ, hmaskυ⟩, hendυ, hpadυ,
                  by simpa only [r] using hlocalυ, hcolυ⟩
            refine ⟨τ, ?_, ?_⟩
            · have hr : Run B selectUnsplitMatrix σ τ _ := hr₁.seq
                (Run.ite_false hc0 (Run.ite_false hc1
                  (Run.ite_false hc2 (Run.ite_false hc3
                    (Run.ite_true (htrue 4 (by omega) hk4) hr₂)))))
              simpa only [selectUnsplitMatrix, selectByKind] using
                hr.mono (K' := max (72 * M.size + 137) 421 + 100) (by simp only [Cond.size, Expr.size] <;> omega)
            · rw [← hvalue]
              simp only [spernerQPPaddedKKTMatrixByKind,hk0,hk1,hk2,hk3,hk4,if_true,if_false]
              exact hout
          · have hc4 := hfalse 4 (by omega) hk4
            have hk5 : k = 5 := by
              have hle := paddedKind_le_five q.n q.m row.val
              dsimp [k] at *
              omega
            let r : Fin (R q) := ⟨l, hlocal.2.2.2.2.2 hk5⟩
            obtain ⟨τ, hr₂, hout⟩ :=
              (SpernerQPPaddedKKTInactiveMatrixRAM.selectInactiveEntry_spec
                B q r col hRows hU (by omega))
                υ ⟨⟨hqυ, hmaskυ⟩, hendυ, hpadυ,
                  by simpa only [r] using hlocalυ, hcolυ⟩
            refine ⟨τ, ?_, ?_⟩
            · have hr : Run B selectUnsplitMatrix σ τ _ := hr₁.seq
                (Run.ite_false hc0 (Run.ite_false hc1
                  (Run.ite_false hc2 (Run.ite_false hc3
                    (Run.ite_false hc4 hr₂)))))
              simpa only [selectUnsplitMatrix, selectByKind] using
                hr.mono (K' := max (72 * M.size + 137) 421 + 100) (by simp only [Cond.size, Expr.size] <;> omega)
            · rw [← hvalue]
              simp only [spernerQPPaddedKKTMatrixByKind,
                hk0, hk1, hk2, hk3, hk4, if_false]
              change FractionOutput
                (if col.val < V q then 0
                else if q.maskNumeric l then 0
                else -(if l = col.val - V q then (1 : ℚ) else 0)) τ
              have neg_indicator (p : Prop) [Decidable p] :
                  -(if p then (1 : ℚ) else 0) = (if p then -1 else 0) := by split <;> norm_num
              rw [neg_indicator]
              exact hout

end FairDivision.FE.SpernerQPPaddedKKTUnsplitMatrixRAM
