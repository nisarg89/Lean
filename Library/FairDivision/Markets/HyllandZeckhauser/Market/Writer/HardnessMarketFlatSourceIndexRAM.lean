import FairDivision.Markets.HyllandZeckhauser.Market.Writer.HardnessMarketFlatWordQuotientBridge
import ArithmeticPrograms.RAM.SparseSelectedMinorWordOutput
import Mathlib.Tactic

/-!
# Bounded row and column source addresses for market expansion

At flat cell `i`, buyer fields come from short-array address
`i / market.size`; good fields come from `i % market.size`.  IMP+ has
word division but no primitive remainder, so the latter is computed
as `i - (i / market.size) * market.size`.  Every intermediate remains
below the flat cell address bound.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketFlatSourceIndexRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

inductive Axis where
  | row | column
  deriving DecidableEq

/-- The fixed bounded arithmetic for a source-array address. -/
def sourceIndexExpr : Axis → Expr
  | .row =>
      .div (.var "market.cell") (.var "market.size")
  | .column =>
      .sub (.var "market.cell")
        (.mul
          (.div (.var "market.cell")
            (.var "market.size"))
          (.var "market.size"))

def Axis.index (a : Axis) (i N : ℕ) : ℕ :=
  match a with
  | .row => i / N
  | .column => i % N

/-- The two addresses are exact under bounded IMP+ evaluation. -/
theorem sourceIndexExpr_evalB
    (a : Axis) (B i N : ℕ) (σ : Env)
    (hi : σ.vars "market.cell" = i)
    (hN : σ.vars "market.size" = N)
    (hiB : i < B) (hNB : N < B) :
    (sourceIndexExpr a).evalB B σ =
      some (a.index i N) := by
  have hcell : (Expr.var "market.cell").evalB B σ =
      some i := by
    simpa only [hi] using
      (evalB_var (B := B) (σ := σ)
        (x := "market.cell")
        (by simpa only [hi] using hiB))
  have hsize : (Expr.var "market.size").evalB B σ =
      some N := by
    simpa only [hN] using
      (evalB_var (B := B) (σ := σ)
        (x := "market.size")
        (by simpa only [hN] using hNB))
  have hquotB : i / N < B :=
    (Nat.div_le_self i N).trans_lt hiB
  have hquot :
      (Expr.div (.var "market.cell")
        (.var "market.size")).evalB B σ =
          some (i / N) := by
    simpa only [Bop.apply_div] using
      (evalB_bin (op := .div) hcell hsize
        (show Bop.div.apply i N < B by
          simpa only [Bop.apply_div] using hquotB))
  cases a with
  | row =>
      simpa [sourceIndexExpr, Axis.index] using hquot
  | column =>
      have hprodLe : (i / N) * N ≤ i :=
        Nat.div_mul_le_self i N
      have hprodB : (i / N) * N < B :=
        hprodLe.trans_lt hiB
      have hprod :
          (Expr.mul
            (.div (.var "market.cell")
              (.var "market.size"))
            (.var "market.size")).evalB B σ =
              some ((i / N) * N) := by
        simpa only [Bop.apply_mul] using
          (evalB_bin (op := .mul) hquot hsize
            (show Bop.mul.apply
              (i / N) N < B by
              simpa only [Bop.apply_mul]
                using hprodB))
      have hremB : i - (i / N) * N < B := by
        omega
      have hrem :
          (Expr.sub (.var "market.cell")
            (.mul
              (.div (.var "market.cell")
                (.var "market.size"))
              (.var "market.size"))).evalB B σ =
                some (i - (i / N) * N) := by
        simpa only [Bop.apply_sub] using
          (evalB_bin (op := .sub) hcell hprod
            (show Bop.sub.apply i
              ((i / N) * N) < B by
              simpa only [Bop.apply_sub]
                using hremB))
      have hmod : i - (i / N) * N = i % N :=
        (Nat.mod_eq_sub_div_mul (x := i) (k := N)).symm
      simpa [sourceIndexExpr, Axis.index,
        hmod] using hrem

end MarketFlatSourceIndexRAM
end FairDivision.FE.Hardness
