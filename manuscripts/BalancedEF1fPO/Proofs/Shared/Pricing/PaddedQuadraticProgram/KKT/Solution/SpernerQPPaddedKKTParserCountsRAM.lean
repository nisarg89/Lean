import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTFinEquiv
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Fixed arithmetic for the framed FE exact-LP reply dimensions

The exact LP certificate does not carry dimensions.  The framed query prefix
leaves `n,m` in registers, so this fixed command derives the padded row and
split-column counts and sets the imported rational-vector reader's count to
the total optimal primal-plus-dual payload length.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTParserCountsRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open FairDivision.FE

/-- Original FE upper-constraint row count. -/
def baseRows : Expr :=
  .add (.mul (.var "fe.n") (.var "fe.m"))
    (.add (.mul (.lit 5) (.var "fe.n"))
      (.mul (.lit 2) (.var "fe.m")))

/-- Original FE QP coordinate count. -/
def baseVars : Expr :=
  .add (.var "fe.n") (.add (.var "fe.m") (.var "fe.n"))

def paddedRows : Expr :=
  .add (.mul (.lit 4) baseRows) (.mul (.lit 2) baseVars)

def paddedSplit : Expr :=
  .mul (.lit 2) (.add baseVars baseRows)

def initializeCounts : Com :=
  .seq (.assign "fe.rows" paddedRows)
    (.seq (.assign "fe.split" paddedSplit)
      (.assign "vec.n" (.add (.var "fe.rows") (.var "fe.split"))))

theorem paddedRows_formula (n m : ℕ) :
    spernerQPPaddedKKTRowCount n m =
      4 * (n * m) + 24 * n + 10 * m := by
  simp [spernerQPPaddedKKTRowCount, spernerQPRowCount]
  ring

theorem paddedSplit_formula (n m : ℕ) :
    spernerQPPaddedKKTSplitCount n m =
      2 * (n * m) + 14 * n + 6 * m := by
  simp [spernerQPPaddedKKTSplitCount, spernerQPRowCount]
  ring

theorem paddedPayload_formula (n m : ℕ) :
    spernerQPPaddedKKTRowCount n m +
      spernerQPPaddedKKTSplitCount n m =
      6 * (n * m) + 38 * n + 16 * m := by
  rw [paddedRows_formula, paddedSplit_formula]
  omega

theorem initializeCounts_spec (B n m r : ℕ)
    (hn : n ≤ r) (hm : m ≤ r)
    (hB : 100 * (r + 4) ^ 2 < B) :
    Spec B
      (fun σ => σ.vars "fe.n" = n ∧ σ.vars "fe.m" = m)
      initializeCounts
      (fun _ τ =>
        τ.vars "fe.rows" = spernerQPPaddedKKTRowCount n m ∧
        τ.vars "fe.split" = spernerQPPaddedKKTSplitCount n m ∧
        τ.vars "vec.n" =
          spernerQPPaddedKKTRowCount n m +
            spernerQPPaddedKKTSplitCount n m)
      100 := by
  have hnm : n * m ≤ r * r := Nat.mul_le_mul hn hm
  have hsmall : 100 * (r + 4) ^ 2 < B := hB
  have hPayload : 6 * (n * m) + 38 * n + 16 * m + 10 < B := by
    nlinarith
  rintro σ ⟨hσn, hσm⟩
  unfold initializeCounts paddedRows paddedSplit baseRows baseVars
  run_vcg
  all_goals simp_all [initializeCounts, paddedRows, paddedSplit,
    baseRows, baseVars, Env.setVar,
    spernerQPPaddedKKTRowCount, spernerQPPaddedKKTSplitCount,
    spernerQPRowCount]
  all_goals first | omega | ring | nlinarith

end FairDivision.FE.SpernerQPPaddedKKTParserCountsRAM
