import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentParetoMatrixClassifierRAM
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# RHS, objective, and flat-segment Pareto LP classification

The constant-depth commands complete the numeric classification of
each row-major matrix/RHS/objective entry. No query-sized branch tree
is generated in the Lean source or on the RAM.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def rationalParetoRhsClassify : Com :=
  .ite (.lt (.var "fe.row")
      (.mul (.lit 2) (.var "fe.m")))
    (.ite (.eq (.sub (.var "fe.row")
        (.mul (.div (.var "fe.row") (.lit 2)) (.lit 2)))
        (.lit 1))
      (rationalParetoEmitLiteralKind (.lit 1))
      (rationalParetoEmitLiteralKind (.lit 2)))
  (.ite (.lt (.var "fe.row")
      (.add (.mul (.lit 2) (.var "fe.m"))
        (.mul (.lit 2) (.var "fe.n"))))
    (.ite (.eq (.sub
        (.sub (.var "fe.row")
          (.mul (.lit 2) (.var "fe.m")))
        (.mul (.div (.sub (.var "fe.row")
          (.mul (.lit 2) (.var "fe.m"))) (.lit 2))
          (.lit 2))) (.lit 1))
      (rationalParetoEmitLiteralKind (.lit 5))
      (rationalParetoEmitLiteralKind (.lit 4)))
  (.ite (.lt (.var "fe.row")
      (.add (.add (.mul (.lit 2) (.var "fe.m"))
        (.mul (.lit 2) (.var "fe.n"))) (.var "fe.n")))
    (rationalParetoEmitBankCode
      (.sub (.add (.mul (.var "fe.n") (.var "fe.m"))
        (.var "fe.row"))
        (.add (.mul (.lit 2) (.var "fe.m"))
          (.mul (.lit 2) (.var "fe.n")))))
  (.ite (.eq (.var "fe.row")
      (.add (.add (.mul (.lit 2) (.var "fe.m"))
        (.mul (.lit 2) (.var "fe.n"))) (.var "fe.n")))
    (rationalParetoEmitBankCode
      (.add (.mul (.var "fe.n") (.var "fe.m"))
        (.var "fe.n")))
    (rationalParetoEmitLiteralKind (.lit 1)))))

theorem rationalParetoRhsClassify_spec
    (B n m row : ℕ)
    (hB : 6 < B)
    (hN : n * m + 2 * m + 3 * n + 2 < B)
    (hr : row < rationalParetoLaxRows n m) :
    Spec B
      (fun σ => σ.vars "fe.n" = n ∧
        σ.vars "fe.m" = m ∧ σ.vars "fe.row" = row)
      rationalParetoRhsClassify
      (fun _ τ => τ.vars "fe.entry.kind" =
        (rationalParetoRhsNumericCode n m row).kind ∧
        ((rationalParetoRhsNumericCode n m row).kind = 6 →
          τ.vars "fe.bank.index" =
            (rationalParetoRhsNumericCode n m row).bankIndex ∧
          τ.vars "fe.bank.negative" = 1))
      180 := by
  have hRowsB : rationalParetoLaxRows n m < B := by
    dsimp [rationalParetoLaxRows]
    omega
  have hrB : row < B := hr.trans hRowsB
  rintro σ ⟨hn, hm, hrow⟩
  run_vcg
  all_goals simp_all [rationalParetoRhsClassify,
    rationalParetoEmitLiteralKind,
    rationalParetoEmitBankCode,
    rationalParetoRhsNumericCode, rationalParetoLaxRows,
    rationalParetoNumericLiteral,
    rationalParetoNumericBank,
    Bop.apply_add, Bop.apply_sub,
    Bop.apply_mul, Bop.apply_div,
    Nat.mod_eq_sub_mul_div]
  all_goals (try split_ifs) <;> (try simp_all) <;> omega

def rationalParetoCostClassify : Com :=
  .ite (.eq (.var "fe.col")
      (.mul (.var "fe.n") (.var "fe.m")))
    (rationalParetoEmitLiteralKind (.lit 1))
    (rationalParetoEmitLiteralKind (.lit 0))

theorem rationalParetoCostClassify_spec
    (B n m col : ℕ)
    (hB : 6 < B)
    (hN : n * m < B)
    (hnB : n < B) (hmB : m < B) (hcB : col < B) :
    Spec B
      (fun σ => σ.vars "fe.n" = n ∧
        σ.vars "fe.m" = m ∧ σ.vars "fe.col" = col)
      rationalParetoCostClassify
      (fun _ τ => τ.vars "fe.entry.kind" =
        (rationalParetoCostNumericCode n m col).kind)
      16 := by
  rintro σ ⟨hn, hm, hcol⟩
  run_vcg
  all_goals simp_all [rationalParetoCostClassify,
    rationalParetoEmitLiteralKind,
    rationalParetoCostNumericCode,
    rationalParetoNumericLiteral,
    Bop.apply_mul]

/-- The physical flattened classifier. `build.i` is the next LP datum;
the writer's `fe.rows` and `fe.split` registers provide the dimensions. -/
def rationalParetoFlatClassify : Com :=
  .ite (.lt (.var "build.i")
      (.mul (.var "fe.rows") (.var "fe.split")))
    (.seq (.assign "fe.row"
      (.div (.var "build.i") (.var "fe.split")))
      (.seq (.assign "fe.col"
        (.sub (.var "build.i")
          (.mul (.var "fe.row") (.var "fe.split"))))
        rationalParetoMatrixClassify))
  (.ite (.lt (.var "build.i")
      (.add (.mul (.var "fe.rows") (.var "fe.split"))
        (.var "fe.rows")))
    (.seq (.assign "fe.row"
      (.sub (.var "build.i")
        (.mul (.var "fe.rows") (.var "fe.split"))))
      rationalParetoRhsClassify)
    (.seq (.assign "fe.col"
      (.sub (.var "build.i")
        (.add (.mul (.var "fe.rows") (.var "fe.split"))
          (.var "fe.rows"))))
      rationalParetoCostClassify))

/-- The segment arithmetic is the only nonconstant work outside the
three fixed classification trees. -/
theorem rationalParetoFlatClassify_spec
    (B n m k : ℕ)
    (hB : 6 < B)
    (hN : rationalParetoLaxEntryCount n m +
      n * m + 2 * m + 3 * n + 2 < B)
    (hk : k < rationalParetoLaxEntryCount n m) :
    Spec B
      (fun σ => σ.vars "fe.n" = n ∧
        σ.vars "fe.m" = m ∧
        σ.vars "fe.rows" = rationalParetoLaxRows n m ∧
        σ.vars "fe.split" = rationalParetoLaxColumns n m ∧
        σ.vars "build.i" = k)
      rationalParetoFlatClassify
      (fun _ τ => τ.vars "fe.entry.kind" =
        (rationalParetoFlatNumericCode n m k).kind ∧
        ((rationalParetoFlatNumericCode n m k).kind = 6 →
          τ.vars "fe.bank.index" =
            (rationalParetoFlatNumericCode n m k).bankIndex ∧
          τ.vars "fe.bank.negative" = 1))
      450 := by
  set_option maxHeartbeats 2000000 in
    have hS : 0 < rationalParetoLaxColumns n m := by
      simp [rationalParetoLaxColumns]
    have hL : rationalParetoLaxEntryCount n m < B := by omega
    have hkB : k < B := hk.trans hL
    have hMatrixB :
        rationalParetoLaxRows n m * rationalParetoLaxColumns n m < B := by
      dsimp [rationalParetoLaxEntryCount] at hL
      omega
    have hRowsB : rationalParetoLaxRows n m < B := by
      dsimp [rationalParetoLaxEntryCount] at hL
      omega
    have hSplitB : rationalParetoLaxColumns n m < B := by
      dsimp [rationalParetoLaxEntryCount] at hL
      omega
    have hRowOfMatrix
        (h : k < rationalParetoLaxRows n m * rationalParetoLaxColumns n m) :
        k / rationalParetoLaxColumns n m < rationalParetoLaxRows n m := by
      exact (Nat.div_lt_iff_lt_mul hS).2 h
    have hColOfMatrix :
        k % rationalParetoLaxColumns n m < rationalParetoLaxColumns n m :=
      Nat.mod_lt _ hS
    have hdivB : k / rationalParetoLaxColumns n m < B :=
      (Nat.div_le_self _ _).trans_lt hkB
    have hmulB :
        (k / rationalParetoLaxColumns n m) * rationalParetoLaxColumns n m < B :=
      (Nat.div_mul_le_self _ _).trans_lt hkB
    have hmod :
        k - (k / rationalParetoLaxColumns n m) * rationalParetoLaxColumns n m =
          k % rationalParetoLaxColumns n m := by
      simpa [Nat.mul_comm] using
        (Nat.mod_eq_sub_mul_div (x := k)
          (k := rationalParetoLaxColumns n m)).symm
    have hRhsRow
        (hA : ¬k < rationalParetoLaxRows n m * rationalParetoLaxColumns n m)
        (hR : k < rationalParetoLaxRows n m * rationalParetoLaxColumns n m +
          rationalParetoLaxRows n m) :
        k - rationalParetoLaxRows n m * rationalParetoLaxColumns n m <
          rationalParetoLaxRows n m := by omega
    let R := rationalParetoLaxRows n m
    let S := rationalParetoLaxColumns n m
    have hSmall : n*m+2*m+3*n+2 < B := by omega
    have hRSB : R*S+R < B := by
      change rationalParetoLaxRows n m * rationalParetoLaxColumns n m + rationalParetoLaxRows n m < B
      dsimp [rationalParetoLaxEntryCount] at hL
      omega
    rintro σ ⟨hn,hm,hrows,hsplit,hindex⟩
    have varRead {ρ : Env} {name : String} {v : ℕ} (e : ρ.vars name=v) (cap : v<B) :
        (Expr.var name).evalB B ρ=some v := evalB_var_iff.mpr ⟨e.symm,by simpa only [e] using cap⟩
    have eK := varRead hindex hkB
    have eR := varRead hrows hRowsB
    have eS := varRead hsplit hSplitB
    have eP : (Expr.mul (.var "fe.rows") (.var "fe.split")).evalB B σ = some (R*S) :=
      evalB_bin eR eS hMatrixB
    have eU : (Expr.add (.mul (.var "fe.rows") (.var "fe.split")) (.var "fe.rows")).evalB B σ =
        some (R*S+R) := evalB_bin eP eR hRSB
    by_cases left : k < R*S
    · let i := k/S
      let j := k%S
      let θ := σ.setVar "fe.row" i
      let υ := θ.setVar "fe.col" j
      have er : (Expr.div (.var "build.i") (.var "fe.split")).evalB B σ = some i :=
        evalB_bin eK eS hdivB
      have first := Run.assign (x := "fe.row") er
      have ep : (Expr.mul (.var "fe.row") (.var "fe.split")).evalB B θ=some (i*S) := by
        have hi : θ.vars "fe.row"=i := by simp [θ]
        have hs : θ.vars "fe.split"=S := by simpa [θ,S] using hsplit
        exact evalB_bin (varRead hi hdivB) (varRead hs hSplitB) hmulB
      have ec : (Expr.sub (.var "build.i") (.mul (.var "fe.row") (.var "fe.split"))).evalB B θ=some j := by
        have hk' : θ.vars "build.i"=k := by simp [θ,hindex]
        simpa only [Bop.apply_sub,i,j,S,hmod] using evalB_bin (op:=.sub) (varRead hk' hkB) ep (by
          change k-i*S<B
          omega)
      have second := Run.assign (x := "fe.col") ec
      obtain ⟨τ,hr,hout⟩ := rationalParetoMatrixClassify_spec B n m i j hB hSmall
        (hRowOfMatrix left) hColOfMatrix υ (by simp [υ,θ,hn,hm])
      have flag := evalB_condLt eK eP
      refine ⟨τ,?_,?_⟩
      · exact (Run.ite_true (by simpa [left] using flag) (first.seq (second.seq hr))).mono (by decide)
      · dsimp [R,S] at left
        simpa only [rationalParetoFlatNumericCode,if_pos left] using hout
    · have flag := evalB_condLt eK eP
      have flag' := evalB_condLt eK eU
      by_cases mid : k < R*S+R
      · let i := k-R*S
        let θ := σ.setVar "fe.row" i
        have ei : (Expr.sub (.var "build.i") (.mul (.var "fe.rows") (.var "fe.split"))).evalB B σ=some i :=
          evalB_bin eK eP (by change k-R*S<B; omega)
        have first := Run.assign (x:="fe.row") ei
        obtain ⟨τ,hr,hout⟩ := rationalParetoRhsClassify_spec B n m i hB hSmall
          (hRhsRow left mid) θ (by simp [θ,hn,hm])
        refine ⟨τ,?_,?_⟩
        · exact (Run.ite_false (by simpa [left] using flag)
            (Run.ite_true (by simpa [mid] using flag') (first.seq hr))).mono (by decide)
        · dsimp [R,S] at left mid
          simpa only [rationalParetoFlatNumericCode,if_neg left,if_pos mid] using hout
      · let j := k-(R*S+R)
        let θ := σ.setVar "fe.col" j
        have ej : (Expr.sub (.var "build.i") (.add (.mul (.var "fe.rows") (.var "fe.split"))
            (.var "fe.rows"))).evalB B σ=some j := evalB_bin eK eU (by change k-(R*S+R)<B; omega)
        have first := Run.assign (x:="fe.col") ej
        obtain ⟨τ,hr,hout⟩ := rationalParetoCostClassify_spec B n m j hB (by omega) (by omega)
          (by omega) (by dsimp [j]; omega) θ (by simp [θ,hn,hm])
        refine ⟨τ,?_,?_⟩
        · exact (Run.ite_false (by simpa [left] using flag)
            (Run.ite_false (by simpa [mid] using flag') (first.seq hr))).mono (by decide)
        · dsimp [R,S] at left mid
          simp only [rationalParetoFlatNumericCode,if_neg left,if_neg mid]
          refine ⟨hout,?_⟩
          simp [rationalParetoCostNumericCode,rationalParetoNumericLiteral]
          split <;> simp

end FairDivision.FE
