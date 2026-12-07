import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTFinEquiv
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Fixed-cost positive/negative split LP column decoder

The nonnegative LP has two equal-length blocks. This command computes
which copy a numeric split column belongs to and its index within the
unsplit primal-plus-multiplier block. It uses only the registered total
split-column count and one comparison.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTSplitIndexRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open FairDivision.FE

def unsplitCount (n m : ℕ) : ℕ :=
  n + (m + n) + spernerQPRowCount n m

def setSplitIndex : Com :=
  .seq (.assign "base.unsplitCount"
      (.div (.var "fe.split") (.lit 2)))
    (.ite (.lt (.var "select.col") (.var "base.unsplitCount"))
      (.seq (.assign "base.positiveSplit" (.lit 1))
        (.assign "base.unsplitCol" (.var "select.col")))
      (.seq (.assign "base.positiveSplit" (.lit 0))
        (.assign "base.unsplitCol"
          (.sub (.var "select.col") (.var "base.unsplitCount")))))

theorem splitCount_eq (n m : ℕ) :
    spernerQPPaddedKKTSplitCount n m = 2 * unsplitCount n m := by
  simp [spernerQPPaddedKKTSplitCount, unsplitCount] <;> ring

theorem setSplitIndex_spec (B n m : ℕ)
    (c : Fin (spernerQPPaddedKKTSplitCount n m))
    (hB : 2 < B)
    (hSB : spernerQPPaddedKKTSplitCount n m < B) :
    Spec B
      (fun σ =>
        σ.vars "fe.split" = spernerQPPaddedKKTSplitCount n m ∧
        σ.vars "select.col" = c.val)
      setSplitIndex
      (fun _ τ =>
        τ.vars "base.unsplitCount" = unsplitCount n m ∧
        τ.vars "base.positiveSplit" =
          (if c.val < unsplitCount n m then 1 else 0) ∧
        τ.vars "base.unsplitCol" =
          (if c.val < unsplitCount n m then c.val
          else c.val - unsplitCount n m) ∧
        τ.vars "fe.split" = spernerQPPaddedKKTSplitCount n m ∧
        τ.vars "select.col" = c.val)
      20 := by
  have hcB : c.val < B := c.isLt.trans hSB
  have hUB : unsplitCount n m < B := by
    rw [splitCount_eq] at hSB
    omega
  have hdiv : spernerQPPaddedKKTSplitCount n m / 2 =
      unsplitCount n m := by
    rw [splitCount_eq]
    omega
  have hlocalB : c.val - unsplitCount n m < B :=
    (Nat.sub_le _ _).trans_lt hcB
  rintro σ ⟨hS, hc⟩
  run_vcg
  all_goals simp_all [setSplitIndex, hdiv, Env.setVar,
    Bop.apply_div, Bop.apply_sub]
  all_goals omega

end FairDivision.FE.SpernerQPPaddedKKTSplitIndexRAM
