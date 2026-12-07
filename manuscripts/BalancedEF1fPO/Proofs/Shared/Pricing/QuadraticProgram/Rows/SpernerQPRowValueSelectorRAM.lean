import Mathlib.Data.List.GetD
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPRowValueByKind
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPBaseRowKindLocalBounds
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Dual.SpernerQPDualRowValueRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPBoundCoordinateValueRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Dual.SpernerQPPositiveAboveXiValueRAM
import Mathlib.Tactic

/-!
# Eight-family exact FE QP row-value selector

The value selector computes the literal row value at the canonicalized
query point.  Its positive-part families read ξ and apply `max(ξ,0)`;
they never trust the independent auxiliary `u` array.  The dual branch
uses the row-major quotient/remainder and rational addition.


-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FairDivision.FE.SpernerQPRowValueSelectorRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.FE
open SpernerQPBaseRowEndpointsRAM
open SpernerQPBaseRowKindRAM

def selectByKind : Com :=
  .ite (.eq (.var "base.kind") (.lit 0))
    SpernerQPDualRowValueRAM.selectDualRowValue
  (.ite (.eq (.var "base.kind") (.lit 1))
    (SpernerQPPointCoordinateRAM.loadAt "fe.xi" "base.local")
  (.ite (.eq (.var "base.kind") (.lit 2))
    SpernerQPBoundCoordinateValueRAM.negativeXi
  (.ite (.eq (.var "base.kind") (.lit 3))
    (SpernerQPPointCoordinateRAM.loadAt "fe.price" "base.local")
  (.ite (.eq (.var "base.kind") (.lit 4))
    SpernerQPBoundCoordinateValueRAM.negativePrice
  (.ite (.eq (.var "base.kind") (.lit 5))
    SpernerQPPositiveCoordinateRAM.loadPositiveXi
  (.ite (.eq (.var "base.kind") (.lit 6))
    SpernerQPBoundCoordinateValueRAM.negativePositiveXi
    SpernerQPPositiveAboveXiValueRAM.selectPositiveAboveXiValue))))))

def selectRowValue : Com :=
  .seq classifyBaseRow selectByKind

private theorem query_frame {B K : ℕ} {c : Com}
    {σ τ : Env} (q : SpernerQPPaddedKKTQuery)
    (h : q.Represented σ) (hr : Run B c σ τ K)
    (hf : ∀ f ∈ ["fe.n", "fe.m", "fe.D", "fe.C"],
      f ∉ c.wvars) (ha : c.warrs = []) : q.Represented τ :=
  q.represented_frame h hr hf (by
    intro a ha' suffix hs
    rw [ha]
    simp)

/-- Complete fixed-depth selector, with one uniform rational-height cap. -/
theorem selectRowValue_spec (B M : ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (row : Fin (spernerQPRowCount q.n q.m))
    (hRows : spernerQPRowCount q.n q.m < B)
    (h7 : 7 < B) (hWord : 2 * M ^ 2 + 3 < B)
    (hxi : ∀ i, Height (q.x.xi i) M)
    (hprice : ∀ g, Height (q.x.price g) M) :
    Spec B
      (fun σ => q.Represented σ ∧ Endpoints q.n q.m σ ∧
        σ.vars "base.row" = row.val)
      selectRowValue
      (fun _ τ => q.Represented τ ∧
        FractionOutput (spernerQPRowValueByKind q.x
          (baseKind q.n q.m row.val)
          (baseLocal q.n q.m row.val)) τ)
      (72 * M.size + 300) := by
  let k := baseKind q.n q.m row.val
  let l := baseLocal q.n q.m row.val
  have hbounds := SpernerQPBaseRowKindLocalBounds.local_bounds
    q.n q.m row
  have hkB : k < B := (baseKind_le_seven _ _ _).trans_lt h7
  have hlB : l < B :=
    (baseLocal_le _ _ _).trans_lt (row.isLt.trans hRows)
  have h1 : 1 < B := by omega
  have hMB : M < B := by nlinarith
  have hGetXi (i : Fin q.n) :
      (List.ofFn q.x.xi).getD i.val 0 = q.x.xi i := by
    rw [List.getD_eq_getElem (List.ofFn q.x.xi) 0
      (by simpa only [List.length_ofFn] using i.isLt)]
    simp only [List.getElem_ofFn]
  have hGetPrice (g : Fin q.m) :
      (List.ofFn q.x.price).getD g.val 0 = q.x.price g := by
    rw [List.getD_eq_getElem (List.ofFn q.x.price) 0
      (by simpa only [List.length_ofFn] using g.isLt)]
    simp only [List.getElem_ofFn]
  have hRowExpand (kind index : ℕ) :
      spernerQPRowValueByKind q.x kind index =
      if kind = 0 then
        (List.ofFn q.x.xi).getD (index / q.m) 0 +
          (List.ofFn q.x.price).getD (index % q.m) 0
      else if kind = 1 then (List.ofFn q.x.xi).getD index 0
      else if kind = 2 then -(List.ofFn q.x.xi).getD index 0
      else if kind = 3 then (List.ofFn q.x.price).getD index 0
      else if kind = 4 then -(List.ofFn q.x.price).getD index 0
      else if kind = 5 then max ((List.ofFn q.x.xi).getD index 0) 0
      else if kind = 6 then -(max ((List.ofFn q.x.xi).getD index 0) 0)
      else max ((List.ofFn q.x.xi).getD index 0) 0 -
        (List.ofFn q.x.xi).getD index 0 := by rfl
  intro σ ⟨hq, hend, hrow⟩
  obtain ⟨υ, hr₁, hendυ, hrowυ, hkindυ, hlocalυ⟩ :=
    (classifyBaseRow_spec B q.n q.m row hRows h7)
      σ ⟨hend, hrow⟩
  have hqυ : q.Represented υ :=
    query_frame q hq hr₁
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> decide)
      (by decide)
  have he : (Expr.var "base.kind").evalB B υ = some k := by
    exact evalB_var_iff.mpr ⟨hkindυ.symm, by
      rw [hkindυ]
      exact hkB⟩
  have htrue (j : ℕ) (hj : j < B) (hkj : k = j) :
      (Cond.eq (.var "base.kind") (.lit j)).evalB B υ =
        some true := by
    simpa [hkj] using evalB_condEq he (evalB_lit hj)
  have hfalse (j : ℕ) (hj : j < B) (hkj : k ≠ j) :
      (Cond.eq (.var "base.kind") (.lit j)).evalB B υ =
        some false := by
    simpa [hkj] using evalB_condEq he (evalB_lit hj)
  by_cases hk0 : k = 0
  · have hdual : row.val < q.n * q.m :=
      (kind_zero_iff q.n q.m row.val).mp hk0
    let d : Fin (q.n * q.m) := ⟨row.val, hdual⟩
    have hm : 0 < q.m := by
      by_contra h
      have hz : q.m = 0 := by omega
      simpa [hz] using d.isLt
    have hi : row.val / q.m < q.n := by
      apply (Nat.div_lt_iff_lt_mul hm).2
      exact hdual
    have hg : row.val % q.m < q.m := Nat.mod_lt _ hm
    let agent : Fin q.n := ⟨row.val / q.m, hi⟩
    let good : Fin q.m := ⟨row.val % q.m, hg⟩
    have hDual : Spec B
        (fun σ => q.Represented σ ∧ Endpoints q.n q.m σ ∧
          σ.vars "base.row" = d.val)
        SpernerQPDualRowValueRAM.selectDualRowValue
        (fun _ τ => FractionOutput (q.x.xi agent + q.x.price good) τ)
        (72 * M.size + 168) :=
      SpernerQPDualRowValueRAM.selectDualRowValue_spec
        B M q d hRows hWord (hxi agent) (hprice good)
    obtain ⟨τ, hr₂, hout⟩ :=
      hDual υ ⟨hqυ, hendυ, by simpa only [d] using hrowυ⟩
    have hc0 := htrue 0 (by omega) hk0
    have hvalue :
        spernerQPRowValueByKind q.x k l =
          q.x.xi agent + q.x.price good := by
      have hl : l = row.val := by
        change baseLocal q.n q.m row.val = row.val
        rw [baseLocal, if_pos (show row.val < e0 q.n q.m from hdual)]
      rw [hRowExpand, if_pos hk0, hl]
      exact congrArg₂ (fun x y : ℚ => x + y) (hGetXi agent) (hGetPrice good)
    refine ⟨τ, ?_, ?_, ?_⟩
    · have hr : Run B selectRowValue σ τ
          (100 + (1 + (Cond.eq (.var "base.kind") (.lit 0)).size +
            (72 * M.size + 168))) := by
        unfold selectRowValue selectByKind
        exact hr₁.seq (Run.ite_true hc0 hr₂)
      exact hr.mono (K' := 72 * M.size + 300) (by
        simp only [Cond.size, Expr.size]
        omega)
    · exact query_frame q hqυ hr₂
        (by
          intro f hf
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl | rfl <;> decide)
        (by decide)
    · change FractionOutput (spernerQPRowValueByKind q.x k l) τ
      rw [hvalue]
      simpa only [agent, good, d] using hout
  · have hc0 := hfalse 0 (by omega) hk0
    by_cases hk1 : k = 1
    · let j : Fin q.n := ⟨l, hbounds.2.1 hk1⟩
      obtain ⟨τ, hr₂, hqτ, hout, _⟩ :=
        (SpernerQPPointCoordinateCasesRAM.xi_spec
          B M q "base.local" j h1 hlB hMB (hxi j) (by decide))
          υ ⟨hqυ, by simpa only [j] using hlocalυ⟩
      have hc1 := htrue 1 (by omega) hk1
      refine ⟨τ, ?_, hqτ, ?_⟩
      · have hr : Run B selectRowValue σ τ
            (100 + (1 + (Cond.eq (.var "base.kind") (.lit 0)).size + (1 + (Cond.eq (.var "base.kind") (.lit 1)).size + 17))) := by
          unfold selectRowValue selectByKind
          exact hr₁.seq (Run.ite_false hc0 (Run.ite_true hc1 hr₂))
        exact hr.mono (K' := 72 * M.size + 300) (by
          simp only [Cond.size, Expr.size]
          omega)
      · have hvalue : spernerQPRowValueByKind q.x k l = q.x.xi j := by
          rw [hRowExpand, if_neg hk0, if_pos hk1]
          exact hGetXi j
        change FractionOutput (spernerQPRowValueByKind q.x k l) τ
        rw [hvalue]
        exact hout
    · have hc1 := hfalse 1 (by omega) hk1
      by_cases hk2 : k = 2
      · let j : Fin q.n := ⟨l, hbounds.2.2.1 hk2⟩
        obtain ⟨τ, hr₂, hqτ, _, hout⟩ :=
          (SpernerQPBoundCoordinateValueRAM.negativeXi_spec
            B M q j h1 hMB hlB (hxi j))
            υ ⟨hqυ, by simpa only [j] using hlocalυ⟩
        have hc2 := htrue 2 (by omega) hk2
        refine ⟨τ, ?_, hqτ, ?_⟩
        · have hr : Run B selectRowValue σ τ
              (100 + (1 + (Cond.eq (.var "base.kind") (.lit 0)).size + (1 + (Cond.eq (.var "base.kind") (.lit 1)).size + (1 + (Cond.eq (.var "base.kind") (.lit 2)).size + 21)))) := by
            unfold selectRowValue selectByKind
            exact hr₁.seq (Run.ite_false hc0 (Run.ite_false hc1 (Run.ite_true hc2 hr₂)))
          exact hr.mono (K' := 72 * M.size + 300) (by
            simp only [Cond.size, Expr.size]
            omega)
        · have hvalue : spernerQPRowValueByKind q.x k l = -(q.x.xi j) := by
            rw [hRowExpand, if_neg hk0, if_neg hk1, if_pos hk2]
            exact congrArg (fun x : ℚ => -x) (hGetXi j)
          change FractionOutput (spernerQPRowValueByKind q.x k l) τ
          rw [hvalue]
          exact hout
      · have hc2 := hfalse 2 (by omega) hk2
        by_cases hk3 : k = 3
        · let g : Fin q.m := ⟨l, hbounds.2.2.2.1 hk3⟩
          obtain ⟨τ, hr₂, hqτ, hout, _⟩ :=
            (SpernerQPPointCoordinateCasesRAM.price_spec
              B M q "base.local" g h1 hlB hMB
              (hprice g) (by decide))
              υ ⟨hqυ, by simpa only [g] using hlocalυ⟩
          have hc3 := htrue 3 (by omega) hk3
          refine ⟨τ, ?_, hqτ, ?_⟩
          · have hr : Run B selectRowValue σ τ
                (100 + (1 + (Cond.eq (.var "base.kind") (.lit 0)).size + (1 + (Cond.eq (.var "base.kind") (.lit 1)).size + (1 + (Cond.eq (.var "base.kind") (.lit 2)).size + (1 + (Cond.eq (.var "base.kind") (.lit 3)).size + 17))))) := by
              unfold selectRowValue selectByKind
              exact hr₁.seq (Run.ite_false hc0 (Run.ite_false hc1 (Run.ite_false hc2 (Run.ite_true hc3 hr₂))))
            exact hr.mono (K' := 72 * M.size + 300) (by
              simp only [Cond.size, Expr.size]
              omega)
          · have hvalue : spernerQPRowValueByKind q.x k l = q.x.price g := by
              rw [hRowExpand, if_neg hk0, if_neg hk1, if_neg hk2, if_pos hk3]
              exact hGetPrice g
            change FractionOutput (spernerQPRowValueByKind q.x k l) τ
            rw [hvalue]
            exact hout
        · have hc3 := hfalse 3 (by omega) hk3
          by_cases hk4 : k = 4
          · let g : Fin q.m := ⟨l, hbounds.2.2.2.2.1 hk4⟩
            obtain ⟨τ, hr₂, hqτ, _, hout⟩ :=
              (SpernerQPBoundCoordinateValueRAM.negativePrice_spec
                B M q g h1 hMB hlB (hprice g))
                υ ⟨hqυ, by simpa only [g] using hlocalυ⟩
            have hc4 := htrue 4 (by omega) hk4
            refine ⟨τ, ?_, hqτ, ?_⟩
            · have hr : Run B selectRowValue σ τ
                  (100 + (1 + (Cond.eq (.var "base.kind") (.lit 0)).size + (1 + (Cond.eq (.var "base.kind") (.lit 1)).size + (1 + (Cond.eq (.var "base.kind") (.lit 2)).size + (1 + (Cond.eq (.var "base.kind") (.lit 3)).size + (1 + (Cond.eq (.var "base.kind") (.lit 4)).size + 21)))))) := by
                unfold selectRowValue selectByKind
                exact hr₁.seq (Run.ite_false hc0 (Run.ite_false hc1 (Run.ite_false hc2 (Run.ite_false hc3 (Run.ite_true hc4 hr₂)))))
              exact hr.mono (K' := 72 * M.size + 300) (by
                simp only [Cond.size, Expr.size]
                omega)
            · have hvalue : spernerQPRowValueByKind q.x k l = -(q.x.price g) := by
                rw [hRowExpand, if_neg hk0, if_neg hk1, if_neg hk2, if_neg hk3, if_pos hk4]
                exact congrArg (fun x : ℚ => -x) (hGetPrice g)
              change FractionOutput (spernerQPRowValueByKind q.x k l) τ
              rw [hvalue]
              exact hout
          · have hc4 := hfalse 4 (by omega) hk4
            by_cases hk5 : k = 5
            · let j : Fin q.n :=
                ⟨l, hbounds.2.2.2.2.2.1 hk5⟩
              obtain ⟨τ, hr₂, hqτ, _, hout⟩ :=
                (SpernerQPPositiveCoordinateRAM.loadPositiveXi_spec
                  B M q j h1 hMB hlB (hxi j))
                  υ ⟨hqυ, by simpa only [j] using hlocalυ⟩
              have hc5 := htrue 5 (by omega) hk5
              refine ⟨τ, ?_, hqτ, ?_⟩
              · have hr : Run B selectRowValue σ τ
                    (100 + (1 + (Cond.eq (.var "base.kind") (.lit 0)).size + (1 + (Cond.eq (.var "base.kind") (.lit 1)).size + (1 + (Cond.eq (.var "base.kind") (.lit 2)).size + (1 + (Cond.eq (.var "base.kind") (.lit 3)).size + (1 + (Cond.eq (.var "base.kind") (.lit 4)).size + (1 + (Cond.eq (.var "base.kind") (.lit 5)).size + 33))))))) := by
                  unfold selectRowValue selectByKind
                  exact hr₁.seq (Run.ite_false hc0 (Run.ite_false hc1 (Run.ite_false hc2 (Run.ite_false hc3 (Run.ite_false hc4 (Run.ite_true hc5 hr₂))))))
                exact hr.mono (K' := 72 * M.size + 300) (by
                  simp only [Cond.size, Expr.size]
                  omega)
              · have hvalue : spernerQPRowValueByKind q.x k l = max (q.x.xi j) 0 := by
                  rw [hRowExpand, if_neg hk0, if_neg hk1, if_neg hk2, if_neg hk3, if_neg hk4, if_pos hk5]
                  exact congrArg (fun x : ℚ => max x 0) (hGetXi j)
                change FractionOutput (spernerQPRowValueByKind q.x k l) τ
                rw [hvalue]
                exact hout
            · have hc5 := hfalse 5 (by omega) hk5
              by_cases hk6 : k = 6
              · let j : Fin q.n :=
                  ⟨l, hbounds.2.2.2.2.2.2.1 hk6⟩
                obtain ⟨τ, hr₂, hqτ, _, hout⟩ :=
                  (SpernerQPBoundCoordinateValueRAM.negativePositiveXi_spec
                    B M q j h1 hMB hlB (hxi j))
                    υ ⟨hqυ, by simpa only [j] using hlocalυ⟩
                have hc6 := htrue 6 (by omega) hk6
                refine ⟨τ, ?_, hqτ, ?_⟩
                · have hr : Run B selectRowValue σ τ
                      (100 + (1 + (Cond.eq (.var "base.kind") (.lit 0)).size + (1 + (Cond.eq (.var "base.kind") (.lit 1)).size + (1 + (Cond.eq (.var "base.kind") (.lit 2)).size + (1 + (Cond.eq (.var "base.kind") (.lit 3)).size + (1 + (Cond.eq (.var "base.kind") (.lit 4)).size + (1 + (Cond.eq (.var "base.kind") (.lit 5)).size + (1 + (Cond.eq (.var "base.kind") (.lit 6)).size + 37)))))))) := by
                    unfold selectRowValue selectByKind
                    exact hr₁.seq (Run.ite_false hc0 (Run.ite_false hc1 (Run.ite_false hc2 (Run.ite_false hc3 (Run.ite_false hc4 (Run.ite_false hc5 (Run.ite_true hc6 hr₂)))))))
                  exact hr.mono (K' := 72 * M.size + 300) (by
                    simp only [Cond.size, Expr.size]
                    omega)
                · have hvalue : spernerQPRowValueByKind q.x k l = -(max (q.x.xi j) 0) := by
                    rw [hRowExpand, if_neg hk0, if_neg hk1, if_neg hk2, if_neg hk3, if_neg hk4, if_neg hk5, if_pos hk6]
                    exact congrArg (fun x : ℚ => -(max x 0)) (hGetXi j)
                  change FractionOutput (spernerQPRowValueByKind q.x k l) τ
                  rw [hvalue]
                  exact hout
              · have hc6 := hfalse 6 (by omega) hk6
                have hk7 : k = 7 := by
                  have hle := baseKind_le_seven q.n q.m row.val
                  dsimp [k] at *
                  omega
                let j : Fin q.n :=
                  ⟨l, hbounds.2.2.2.2.2.2.2 hk7⟩
                obtain ⟨τ, hr₂, hout⟩ :=
                  (SpernerQPPositiveAboveXiValueRAM.selectPositiveAboveXiValue_spec
                    B M q j hWord hlB (hxi j))
                    υ ⟨hqυ, by simpa only [j] using hlocalυ⟩
                refine ⟨τ, ?_, ?_, ?_⟩
                · have hr : Run B selectRowValue σ τ
                      (100 + (1 + (Cond.eq (.var "base.kind") (.lit 0)).size + (1 + (Cond.eq (.var "base.kind") (.lit 1)).size + (1 + (Cond.eq (.var "base.kind") (.lit 2)).size + (1 + (Cond.eq (.var "base.kind") (.lit 3)).size + (1 + (Cond.eq (.var "base.kind") (.lit 4)).size + (1 + (Cond.eq (.var "base.kind") (.lit 5)).size + (1 + (Cond.eq (.var "base.kind") (.lit 6)).size + (72 * M.size + 168))))))))) := by
                    unfold selectRowValue selectByKind
                    exact hr₁.seq (Run.ite_false hc0 (Run.ite_false hc1 (Run.ite_false hc2 (Run.ite_false hc3 (Run.ite_false hc4 (Run.ite_false hc5 (Run.ite_false hc6 hr₂)))))))
                  exact hr.mono (K' := 72 * M.size + 300) (by
                    simp only [Cond.size, Expr.size]
                    omega)
                · exact query_frame q hqυ hr₂
                    (by
                      intro f hf
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
                      rcases hf with rfl | rfl | rfl | rfl <;> decide)
                    (by decide)
                · have hvalue : spernerQPRowValueByKind q.x k l = max (q.x.xi j) 0 - q.x.xi j := by
                    rw [hRowExpand, if_neg hk0, if_neg hk1, if_neg hk2, if_neg hk3, if_neg hk4, if_neg hk5, if_neg hk6]
                    exact congrArg (fun x : ℚ => max x 0 - x) (hGetXi j)
                  change FractionOutput (spernerQPRowValueByKind q.x k l) τ
                  rw [hvalue]
                  exact hout

end FairDivision.FE.SpernerQPRowValueSelectorRAM
