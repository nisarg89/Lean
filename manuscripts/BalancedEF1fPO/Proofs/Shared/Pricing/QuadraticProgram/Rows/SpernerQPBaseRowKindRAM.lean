import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPBaseRowEndpointsRAM
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Fixed-cost FE base-row family and local index

This command is independent of `n,m`. It selects one of the eight
manuscript inequality families using the endpoint registers, and exposes
its zero-based local index. The selected family uses `0` for dual rows,
then `1` through `7` in the displayed bound-row order.


-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FairDivision.FE.SpernerQPBaseRowKindRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open FairDivision.FE
open SpernerQPBaseRowEndpointsRAM

def e0 (n m : ℕ) := n * m
def e1 (n m : ℕ) := e0 n m + n
def e2 (n m : ℕ) := e1 n m + n
def e3 (n m : ℕ) := e2 n m + m
def e4 (n m : ℕ) := e3 n m + m
def e5 (n m : ℕ) := e4 n m + n
def e6 (n m : ℕ) := e5 n m + n

def baseKind (n m r : ℕ) : ℕ :=
  if r < e0 n m then 0
  else if r < e1 n m then 1
  else if r < e2 n m then 2
  else if r < e3 n m then 3
  else if r < e4 n m then 4
  else if r < e5 n m then 5
  else if r < e6 n m then 6
  else 7

def baseLocal (n m r : ℕ) : ℕ :=
  if r < e0 n m then r
  else if r < e1 n m then r - e0 n m
  else if r < e2 n m then r - e1 n m
  else if r < e3 n m then r - e2 n m
  else if r < e4 n m then r - e3 n m
  else if r < e5 n m then r - e4 n m
  else if r < e6 n m then r - e5 n m
  else r - e6 n m

def classifyBaseRow : Com :=
  .ite (.lt (.var "base.row") (.var "base.e0"))
    (.seq (.assign "base.kind" (.lit 0))
      (.assign "base.local" (.var "base.row")))
  (.ite (.lt (.var "base.row") (.var "base.e1"))
    (.seq (.assign "base.kind" (.lit 1))
      (.assign "base.local" (.sub (.var "base.row") (.var "base.e0"))))
  (.ite (.lt (.var "base.row") (.var "base.e2"))
    (.seq (.assign "base.kind" (.lit 2))
      (.assign "base.local" (.sub (.var "base.row") (.var "base.e1"))))
  (.ite (.lt (.var "base.row") (.var "base.e3"))
    (.seq (.assign "base.kind" (.lit 3))
      (.assign "base.local" (.sub (.var "base.row") (.var "base.e2"))))
  (.ite (.lt (.var "base.row") (.var "base.e4"))
    (.seq (.assign "base.kind" (.lit 4))
      (.assign "base.local" (.sub (.var "base.row") (.var "base.e3"))))
  (.ite (.lt (.var "base.row") (.var "base.e5"))
    (.seq (.assign "base.kind" (.lit 5))
      (.assign "base.local" (.sub (.var "base.row") (.var "base.e4"))))
  (.ite (.lt (.var "base.row") (.var "base.e6"))
    (.seq (.assign "base.kind" (.lit 6))
      (.assign "base.local" (.sub (.var "base.row") (.var "base.e5"))))
    (.seq (.assign "base.kind" (.lit 7))
      (.assign "base.local" (.sub (.var "base.row") (.var "base.e6"))))))))))

theorem baseKind_le_seven (n m r : ℕ) : baseKind n m r ≤ 7 := by
  unfold baseKind
  split_ifs <;> omega

theorem baseLocal_le (n m r : ℕ) : baseLocal n m r ≤ r := by
  unfold baseLocal
  split_ifs <;> omega

theorem classifyBaseRow_spec (B n m : ℕ)
    (r : Fin (spernerQPRowCount n m))
    (hB : spernerQPRowCount n m < B)
    (h7B : 7 < B) :
    Spec B
      (fun σ => Endpoints n m σ ∧ σ.vars "base.row" = r.val)
      classifyBaseRow
      (fun _ τ =>
        Endpoints n m τ ∧ τ.vars "base.row" = r.val ∧
        τ.vars "base.kind" = baseKind n m r.val ∧
        τ.vars "base.local" = baseLocal n m r.val)
      100 := by
  have hrB : r.val < B := r.isLt.trans hB
  have he0 : e0 n m < B := by
    dsimp [e0, spernerQPRowCount] at *
    omega
  have he1 : e1 n m < B := by
    dsimp [e1, e0, spernerQPRowCount] at *
    omega
  have he2 : e2 n m < B := by
    dsimp [e2, e1, e0, spernerQPRowCount] at *
    omega
  have he3 : e3 n m < B := by
    dsimp [e3, e2, e1, e0, spernerQPRowCount] at *
    omega
  have he4 : e4 n m < B := by
    dsimp [e4, e3, e2, e1, e0, spernerQPRowCount] at *
    omega
  have he5 : e5 n m < B := by
    dsimp [e5, e4, e3, e2, e1, e0,
      spernerQPRowCount] at *
    omega
  have he6 : e6 n m < B := by
    dsimp [e6, e5, e4, e3, e2, e1, e0,
      spernerQPRowCount] at *
    omega
  rintro σ ⟨hend, hrow⟩
  have ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hend
  -- Use the existing literal execution rules without normalizing a generated VCG context.
  have hVar (ρ : Env) (x : String) (v : ℕ)
      (hx : ρ.vars x = v) (hvB : v < B) :
      (Expr.var x).evalB B ρ = some v := by
    exact evalB_var_iff.mpr ⟨hx.symm, by rw [hx]; exact hvB⟩
  have hx0 : σ.vars "base.e0" = e0 n m := by
    dsimp [e0]
    omega
  have ht0 :
      (Cond.lt (.var "base.row") (.var "base.e0")).evalB B σ =
        some (decide (r.val < e0 n m)) :=
    evalB_condLt (hVar σ "base.row" r.val hrow hrB)
      (hVar σ "base.e0" (e0 n m) hx0 he0)
  have hx1 : σ.vars "base.e1" = e1 n m := by
    dsimp [e1, e0]
    omega
  have ht1 :
      (Cond.lt (.var "base.row") (.var "base.e1")).evalB B σ =
        some (decide (r.val < e1 n m)) :=
    evalB_condLt (hVar σ "base.row" r.val hrow hrB)
      (hVar σ "base.e1" (e1 n m) hx1 he1)
  have hx2 : σ.vars "base.e2" = e2 n m := by
    dsimp [e2, e1, e0]
    omega
  have ht2 :
      (Cond.lt (.var "base.row") (.var "base.e2")).evalB B σ =
        some (decide (r.val < e2 n m)) :=
    evalB_condLt (hVar σ "base.row" r.val hrow hrB)
      (hVar σ "base.e2" (e2 n m) hx2 he2)
  have hx3 : σ.vars "base.e3" = e3 n m := by
    dsimp [e3, e2, e1, e0]
    omega
  have ht3 :
      (Cond.lt (.var "base.row") (.var "base.e3")).evalB B σ =
        some (decide (r.val < e3 n m)) :=
    evalB_condLt (hVar σ "base.row" r.val hrow hrB)
      (hVar σ "base.e3" (e3 n m) hx3 he3)
  have hx4 : σ.vars "base.e4" = e4 n m := by
    dsimp [e4, e3, e2, e1, e0]
    omega
  have ht4 :
      (Cond.lt (.var "base.row") (.var "base.e4")).evalB B σ =
        some (decide (r.val < e4 n m)) :=
    evalB_condLt (hVar σ "base.row" r.val hrow hrB)
      (hVar σ "base.e4" (e4 n m) hx4 he4)
  have hx5 : σ.vars "base.e5" = e5 n m := by
    dsimp [e5, e4, e3, e2, e1, e0]
    omega
  have ht5 :
      (Cond.lt (.var "base.row") (.var "base.e5")).evalB B σ =
        some (decide (r.val < e5 n m)) :=
    evalB_condLt (hVar σ "base.row" r.val hrow hrB)
      (hVar σ "base.e5" (e5 n m) hx5 he5)
  have hx6 : σ.vars "base.e6" = e6 n m := by
    dsimp [e6, e5, e4, e3, e2, e1, e0]
    omega
  have ht6 :
      (Cond.lt (.var "base.row") (.var "base.e6")).evalB B σ =
        some (decide (r.val < e6 n m)) :=
    evalB_condLt (hVar σ "base.row" r.val hrow hrB)
      (hVar σ "base.e6" (e6 n m) hx6 he6)
  by_cases hc0 : r.val < e0 n m
  · let υ := σ.setVar "base.kind" 0
    let τ := υ.setVar "base.local" (r.val)
    have hk : Run B (.assign "base.kind" (.lit 0)) σ υ 2 :=
      Run.assign (evalB_lit (by omega))
    have hl : Run B (.assign "base.local" (.var "base.row")) υ τ 2 := by
      apply Run.assign
      exact hVar υ "base.row" r.val (by simp [υ, hrow]) hrB
    have hrun : Run B classifyBaseRow σ τ 8 := by
      unfold classifyBaseRow
      exact Run.ite_true (by simpa [hc0] using ht0) (hk.seq hl)
    refine ⟨τ, hrun.mono (by decide), ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [τ, υ, Endpoints] using hend
    · simp [τ, υ, hrow]
    · simp [τ, υ, baseKind, hc0]
    · simp [τ, υ, baseLocal, hc0]
  · by_cases hc1 : r.val < e1 n m
    · let υ := σ.setVar "base.kind" 1
      let τ := υ.setVar "base.local" (r.val - e0 n m)
      have hk : Run B (.assign "base.kind" (.lit 1)) σ υ 2 :=
        Run.assign (evalB_lit (by omega))
      have hl : Run B (.assign "base.local" (.sub (.var "base.row") (.var "base.e0"))) υ τ 4 := by
        apply Run.assign
        apply evalB_bin_iff.mpr
        refine ⟨r.val, e0 n m,
          hVar υ "base.row" r.val (by simp [υ, hrow]) hrB,
          hVar υ "base.e0" (e0 n m) (by simp [υ, hx0]) he0,
          rfl, (Nat.sub_le r.val (e0 n m)).trans_lt hrB⟩
      have hrun : Run B classifyBaseRow σ τ 14 := by
        unfold classifyBaseRow
        exact Run.ite_false (by simpa [hc0] using ht0) (Run.ite_true (by simpa [hc1] using ht1) (hk.seq hl))
      refine ⟨τ, hrun.mono (by decide), ?_⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [τ, υ, Endpoints] using hend
      · simp [τ, υ, hrow]
      · simp [τ, υ, baseKind, hc0, hc1]
      · simp [τ, υ, baseLocal, hc0, hc1]
    · by_cases hc2 : r.val < e2 n m
      · let υ := σ.setVar "base.kind" 2
        let τ := υ.setVar "base.local" (r.val - e1 n m)
        have hk : Run B (.assign "base.kind" (.lit 2)) σ υ 2 :=
          Run.assign (evalB_lit (by omega))
        have hl : Run B (.assign "base.local" (.sub (.var "base.row") (.var "base.e1"))) υ τ 4 := by
          apply Run.assign
          apply evalB_bin_iff.mpr
          refine ⟨r.val, e1 n m,
            hVar υ "base.row" r.val (by simp [υ, hrow]) hrB,
            hVar υ "base.e1" (e1 n m) (by simp [υ, hx1]) he1,
            rfl, (Nat.sub_le r.val (e1 n m)).trans_lt hrB⟩
        have hrun : Run B classifyBaseRow σ τ 18 := by
          unfold classifyBaseRow
          exact Run.ite_false (by simpa [hc0] using ht0) (Run.ite_false (by simpa [hc1] using ht1) (Run.ite_true (by simpa [hc2] using ht2) (hk.seq hl)))
        refine ⟨τ, hrun.mono (by decide), ?_⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · simpa [τ, υ, Endpoints] using hend
        · simp [τ, υ, hrow]
        · simp [τ, υ, baseKind, hc0, hc1, hc2]
        · simp [τ, υ, baseLocal, hc0, hc1, hc2]
      · by_cases hc3 : r.val < e3 n m
        · let υ := σ.setVar "base.kind" 3
          let τ := υ.setVar "base.local" (r.val - e2 n m)
          have hk : Run B (.assign "base.kind" (.lit 3)) σ υ 2 :=
            Run.assign (evalB_lit (by omega))
          have hl : Run B (.assign "base.local" (.sub (.var "base.row") (.var "base.e2"))) υ τ 4 := by
            apply Run.assign
            apply evalB_bin_iff.mpr
            refine ⟨r.val, e2 n m,
              hVar υ "base.row" r.val (by simp [υ, hrow]) hrB,
              hVar υ "base.e2" (e2 n m) (by simp [υ, hx2]) he2,
              rfl, (Nat.sub_le r.val (e2 n m)).trans_lt hrB⟩
          have hrun : Run B classifyBaseRow σ τ 22 := by
            unfold classifyBaseRow
            exact Run.ite_false (by simpa [hc0] using ht0) (Run.ite_false (by simpa [hc1] using ht1) (Run.ite_false (by simpa [hc2] using ht2) (Run.ite_true (by simpa [hc3] using ht3) (hk.seq hl))))
          refine ⟨τ, hrun.mono (by decide), ?_⟩
          refine ⟨?_, ?_, ?_, ?_⟩
          · simpa [τ, υ, Endpoints] using hend
          · simp [τ, υ, hrow]
          · simp [τ, υ, baseKind, hc0, hc1, hc2, hc3]
          · simp [τ, υ, baseLocal, hc0, hc1, hc2, hc3]
        · by_cases hc4 : r.val < e4 n m
          · let υ := σ.setVar "base.kind" 4
            let τ := υ.setVar "base.local" (r.val - e3 n m)
            have hk : Run B (.assign "base.kind" (.lit 4)) σ υ 2 :=
              Run.assign (evalB_lit (by omega))
            have hl : Run B (.assign "base.local" (.sub (.var "base.row") (.var "base.e3"))) υ τ 4 := by
              apply Run.assign
              apply evalB_bin_iff.mpr
              refine ⟨r.val, e3 n m,
                hVar υ "base.row" r.val (by simp [υ, hrow]) hrB,
                hVar υ "base.e3" (e3 n m) (by simp [υ, hx3]) he3,
                rfl, (Nat.sub_le r.val (e3 n m)).trans_lt hrB⟩
            have hrun : Run B classifyBaseRow σ τ 26 := by
              unfold classifyBaseRow
              exact Run.ite_false (by simpa [hc0] using ht0) (Run.ite_false (by simpa [hc1] using ht1) (Run.ite_false (by simpa [hc2] using ht2) (Run.ite_false (by simpa [hc3] using ht3) (Run.ite_true (by simpa [hc4] using ht4) (hk.seq hl)))))
            refine ⟨τ, hrun.mono (by decide), ?_⟩
            refine ⟨?_, ?_, ?_, ?_⟩
            · simpa [τ, υ, Endpoints] using hend
            · simp [τ, υ, hrow]
            · simp [τ, υ, baseKind, hc0, hc1, hc2, hc3, hc4]
            · simp [τ, υ, baseLocal, hc0, hc1, hc2, hc3, hc4]
          · by_cases hc5 : r.val < e5 n m
            · let υ := σ.setVar "base.kind" 5
              let τ := υ.setVar "base.local" (r.val - e4 n m)
              have hk : Run B (.assign "base.kind" (.lit 5)) σ υ 2 :=
                Run.assign (evalB_lit (by omega))
              have hl : Run B (.assign "base.local" (.sub (.var "base.row") (.var "base.e4"))) υ τ 4 := by
                apply Run.assign
                apply evalB_bin_iff.mpr
                refine ⟨r.val, e4 n m,
                  hVar υ "base.row" r.val (by simp [υ, hrow]) hrB,
                  hVar υ "base.e4" (e4 n m) (by simp [υ, hx4]) he4,
                  rfl, (Nat.sub_le r.val (e4 n m)).trans_lt hrB⟩
              have hrun : Run B classifyBaseRow σ τ 30 := by
                unfold classifyBaseRow
                exact Run.ite_false (by simpa [hc0] using ht0) (Run.ite_false (by simpa [hc1] using ht1) (Run.ite_false (by simpa [hc2] using ht2) (Run.ite_false (by simpa [hc3] using ht3) (Run.ite_false (by simpa [hc4] using ht4) (Run.ite_true (by simpa [hc5] using ht5) (hk.seq hl))))))
              refine ⟨τ, hrun.mono (by decide), ?_⟩
              refine ⟨?_, ?_, ?_, ?_⟩
              · simpa [τ, υ, Endpoints] using hend
              · simp [τ, υ, hrow]
              · simp [τ, υ, baseKind, hc0, hc1, hc2, hc3, hc4, hc5]
              · simp [τ, υ, baseLocal, hc0, hc1, hc2, hc3, hc4, hc5]
            · by_cases hc6 : r.val < e6 n m
              · let υ := σ.setVar "base.kind" 6
                let τ := υ.setVar "base.local" (r.val - e5 n m)
                have hk : Run B (.assign "base.kind" (.lit 6)) σ υ 2 :=
                  Run.assign (evalB_lit (by omega))
                have hl : Run B (.assign "base.local" (.sub (.var "base.row") (.var "base.e5"))) υ τ 4 := by
                  apply Run.assign
                  apply evalB_bin_iff.mpr
                  refine ⟨r.val, e5 n m,
                    hVar υ "base.row" r.val (by simp [υ, hrow]) hrB,
                    hVar υ "base.e5" (e5 n m) (by simp [υ, hx5]) he5,
                    rfl, (Nat.sub_le r.val (e5 n m)).trans_lt hrB⟩
                have hrun : Run B classifyBaseRow σ τ 34 := by
                  unfold classifyBaseRow
                  exact Run.ite_false (by simpa [hc0] using ht0) (Run.ite_false (by simpa [hc1] using ht1) (Run.ite_false (by simpa [hc2] using ht2) (Run.ite_false (by simpa [hc3] using ht3) (Run.ite_false (by simpa [hc4] using ht4) (Run.ite_false (by simpa [hc5] using ht5) (Run.ite_true (by simpa [hc6] using ht6) (hk.seq hl)))))))
                refine ⟨τ, hrun.mono (by decide), ?_⟩
                refine ⟨?_, ?_, ?_, ?_⟩
                · simpa [τ, υ, Endpoints] using hend
                · simp [τ, υ, hrow]
                · simp [τ, υ, baseKind, hc0, hc1, hc2, hc3, hc4, hc5, hc6]
                · simp [τ, υ, baseLocal, hc0, hc1, hc2, hc3, hc4, hc5, hc6]
              · let υ := σ.setVar "base.kind" 7
                let τ := υ.setVar "base.local" (r.val - e6 n m)
                have hk : Run B (.assign "base.kind" (.lit 7)) σ υ 2 :=
                  Run.assign (evalB_lit (by omega))
                have hl : Run B (.assign "base.local" (.sub (.var "base.row") (.var "base.e6"))) υ τ 4 := by
                  apply Run.assign
                  apply evalB_bin_iff.mpr
                  refine ⟨r.val, e6 n m,
                    hVar υ "base.row" r.val (by simp [υ, hrow]) hrB,
                    hVar υ "base.e6" (e6 n m) (by simp [υ, hx6]) he6,
                    rfl, (Nat.sub_le r.val (e6 n m)).trans_lt hrB⟩
                have hrun : Run B classifyBaseRow σ τ 34 := by
                  unfold classifyBaseRow
                  exact Run.ite_false (by simpa [hc0] using ht0) (Run.ite_false (by simpa [hc1] using ht1) (Run.ite_false (by simpa [hc2] using ht2) (Run.ite_false (by simpa [hc3] using ht3) (Run.ite_false (by simpa [hc4] using ht4) (Run.ite_false (by simpa [hc5] using ht5) (Run.ite_false (by simpa [hc6] using ht6) (hk.seq hl)))))))
                refine ⟨τ, hrun.mono (by decide), ?_⟩
                refine ⟨?_, ?_, ?_, ?_⟩
                · simpa [τ, υ, Endpoints] using hend
                · simp [τ, υ, hrow]
                · simp [τ, υ, baseKind, hc0, hc1, hc2, hc3, hc4, hc5, hc6]
                · simp [τ, υ, baseLocal, hc0, hc1, hc2, hc3, hc4, hc5, hc6]

end FairDivision.FE.SpernerQPBaseRowKindRAM
