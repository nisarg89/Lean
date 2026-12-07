import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentParetoNumericClass
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Dimension-uniform matrix coefficient classifier

The command branches on the five row blocks of the exact Pareto LP.
Its output is a literal kind or a signed source-bank offset; it does
not itself read or store a rational. The bounds in the Spec include
every intermediate product and offset.
-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def rationalParetoEmitLiteralKind (e : Expr) : Com :=
  .assign "fe.entry.kind" e

def rationalParetoEmitBankCode (index : Expr) : Com :=
  .seq (.assign "fe.bank.index" index)
    (.seq (.assign "fe.bank.negative" (.lit 1))
      (.assign "fe.entry.kind" (.lit 6)))

/-- `fe.row` and `fe.col` are zero-based numeric row/column codes. -/
def rationalParetoMatrixClassify : Com :=
  .ite (.lt (.var "fe.row")
      (.mul (.lit 2) (.var "fe.m")))
    (.ite (.lt (.var "fe.col")
        (.mul (.var "fe.n") (.var "fe.m")))
      (.ite (.eq (.sub (.var "fe.col")
          (.mul (.div (.var "fe.col") (.var "fe.m"))
            (.var "fe.m")))
          (.div (.var "fe.row") (.lit 2)))
        (.ite (.eq (.sub (.var "fe.row")
            (.mul (.div (.var "fe.row") (.lit 2)) (.lit 2)))
            (.lit 1))
          (rationalParetoEmitLiteralKind (.lit 1))
          (rationalParetoEmitLiteralKind (.lit 2)))
        (rationalParetoEmitLiteralKind (.lit 0)))
      (rationalParetoEmitLiteralKind (.lit 0)))
  (.ite (.lt (.var "fe.row")
      (.add (.mul (.lit 2) (.var "fe.m"))
        (.mul (.lit 2) (.var "fe.n"))))
    (.ite (.lt (.var "fe.col")
        (.mul (.var "fe.n") (.var "fe.m")))
      (.ite (.eq (.div (.var "fe.col") (.var "fe.m"))
          (.div (.sub (.var "fe.row")
            (.mul (.lit 2) (.var "fe.m"))) (.lit 2)))
        (.ite (.eq (.sub
            (.sub (.var "fe.row")
              (.mul (.lit 2) (.var "fe.m")))
            (.mul (.div (.sub (.var "fe.row")
              (.mul (.lit 2) (.var "fe.m"))) (.lit 2))
              (.lit 2))) (.lit 1))
          (rationalParetoEmitLiteralKind (.lit 1))
          (rationalParetoEmitLiteralKind (.lit 2)))
        (rationalParetoEmitLiteralKind (.lit 0)))
      (rationalParetoEmitLiteralKind (.lit 0)))
  (.ite (.lt (.var "fe.row")
      (.add (.add (.mul (.lit 2) (.var "fe.m"))
        (.mul (.lit 2) (.var "fe.n"))) (.var "fe.n")))
    (.ite (.lt (.var "fe.col")
        (.mul (.var "fe.n") (.var "fe.m")))
      (.ite (.eq (.div (.var "fe.col") (.var "fe.m"))
          (.sub (.var "fe.row")
            (.add (.mul (.lit 2) (.var "fe.m"))
              (.mul (.lit 2) (.var "fe.n")))))
        (rationalParetoEmitBankCode (.var "fe.col"))
        (rationalParetoEmitLiteralKind (.lit 0)))
      (rationalParetoEmitLiteralKind (.lit 0)))
  (.ite (.eq (.var "fe.row")
      (.add (.add (.mul (.lit 2) (.var "fe.m"))
        (.mul (.lit 2) (.var "fe.n"))) (.var "fe.n")))
    (.ite (.lt (.var "fe.col")
        (.mul (.var "fe.n") (.var "fe.m")))
      (rationalParetoEmitBankCode (.var "fe.col"))
      (.ite (.eq (.var "fe.col")
          (.mul (.var "fe.n") (.var "fe.m")))
        (rationalParetoEmitLiteralKind (.lit 1))
        (rationalParetoEmitLiteralKind (.lit 0))))
    (.ite (.eq (.var "fe.col")
        (.sub (.var "fe.row")
          (.add (.add (.mul (.lit 2) (.var "fe.m"))
            (.mul (.lit 2) (.var "fe.n")))
            (.add (.var "fe.n") (.lit 1)))))
      (rationalParetoEmitLiteralKind (.lit 1))
      (rationalParetoEmitLiteralKind (.lit 0))))))

set_option maxHeartbeats 1000000 in
/-- A fixed RAM decision tree computes the pure numeric code. The
unused bank fields are ignored on literal branches. -/
theorem rationalParetoMatrixClassify_spec
    (B n m row col : ℕ)
    (hB : 6 < B)
    (hN : n * m + 2 * m + 3 * n + 2 < B)
    (hr : row < rationalParetoLaxRows n m)
    (hc : col < rationalParetoLaxColumns n m) :
    Spec B
      (fun σ => σ.vars "fe.n" = n ∧
        σ.vars "fe.m" = m ∧
        σ.vars "fe.row" = row ∧
        σ.vars "fe.col" = col)
      rationalParetoMatrixClassify
      (fun _ τ =>
        τ.vars "fe.entry.kind" =
          (rationalParetoMatrixNumericCode n m row col).kind ∧
        ((rationalParetoMatrixNumericCode n m row col).kind = 6 →
          τ.vars "fe.bank.index" =
            (rationalParetoMatrixNumericCode n m row col).bankIndex ∧
          τ.vars "fe.bank.negative" = 1))
      420 := by
  rintro σ ⟨hn, hm, hrow, hcol⟩
  dsimp [rationalParetoLaxRows,rationalParetoLaxColumns] at hr hc
  have hcDiv := Nat.div_mul_le_self col m
  have hrDiv := Nat.div_mul_le_self row 2
  have hdDiv := Nat.div_mul_le_self (row-2*m) 2
  have hcQuot := Nat.div_le_self col m
  have hrQuot := Nat.div_le_self row 2
  have hdQuot := Nat.div_le_self (row-2*m) 2
  subst n
  subst m
  subst row
  subst col
  run_vcg
  all_goals simp_all [rationalParetoMatrixClassify,
    rationalParetoEmitLiteralKind,
    rationalParetoEmitBankCode,
    rationalParetoMatrixNumericCode,
    rationalParetoNumericLiteral,
    rationalParetoNumericBank,
    Bop.apply_add, Bop.apply_sub,
    Bop.apply_mul, Bop.apply_div,
    Nat.mod_eq_sub_mul_div,Nat.mul_comm]
  all_goals split_ifs <;> simp_all <;> omega

end FairDivision.FE
