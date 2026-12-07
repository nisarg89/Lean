import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketWireTargetSegment
import ArithmeticPrograms.RAM.SparseSelectedMinorWordOutput
import Mathlib.Tactic

/-!
# Bounded remainder for a wire buyer's neighbor rank

Wire buyers are ordered as copy number times outdegree plus neighbor
rank.  This fixed IMP+ arithmetic computes the remainder using
division, multiplication, and subtraction.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketWireRankRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def wireRankExpr : Expr :=
  .sub (.var "descriptor.wireIndex")
    (.mul
      (.div (.var "descriptor.wireIndex")
        (.var "market.outdeg"))
      (.var "market.outdeg"))

def assignWireRank : Com :=
  .assign "descriptor.rank" wireRankExpr

theorem wireRankExpr_evalB
    (B t o : ℕ) (σ : Env)
    (ht : σ.vars "descriptor.wireIndex" = t)
    (ho : σ.vars "market.outdeg" = o)
    (htB : t < B) (hoB : o < B) :
    wireRankExpr.evalB B σ = some (t % o) := by
  have hword : (Expr.var "descriptor.wireIndex").evalB
      B σ = some t := by
    simpa only [ht] using
      (evalB_var (B := B) (σ := σ)
        (x := "descriptor.wireIndex")
        (by simpa only [ht] using htB))
  have hdegree : (Expr.var "market.outdeg").evalB
      B σ = some o := by
    simpa only [ho] using
      (evalB_var (B := B) (σ := σ)
        (x := "market.outdeg")
        (by simpa only [ho] using hoB))
  have hquotB : t / o < B :=
    (Nat.div_le_self t o).trans_lt htB
  have hquot :
      (Expr.div (.var "descriptor.wireIndex")
        (.var "market.outdeg")).evalB B σ =
          some (t / o) := by
    simpa only [Bop.apply_div] using
      (evalB_bin (op := .div) hword hdegree hquotB)
  have hprodB : (t / o) * o < B :=
    (Nat.div_mul_le_self t o).trans_lt htB
  have hprod :
      (Expr.mul
        (.div (.var "descriptor.wireIndex")
          (.var "market.outdeg"))
        (.var "market.outdeg")).evalB B σ =
          some ((t / o) * o) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul) hquot hdegree hprodB)
  have hremB : t - (t / o) * o < B := by omega
  have hrem :
      wireRankExpr.evalB B σ =
        some (t - (t / o) * o) := by
    simpa only [wireRankExpr, Bop.apply_sub] using
      (evalB_bin (op := .sub) hword hprod hremB)
  have hmod : t - (t / o) * o = t % o := Nat.mod_eq_sub_div_mul.symm
  simpa [hmod] using hrem

theorem assignWireRank_run
    (B t o : ℕ) (σ : Env)
    (ht : σ.vars "descriptor.wireIndex" = t)
    (ho : σ.vars "market.outdeg" = o)
    (htB : t < B) (hoB : o < B) :
    Run B assignWireRank σ
      (σ.setVar "descriptor.rank" (t % o))
      (1 + wireRankExpr.size) := by
  simpa [assignWireRank] using
    (Run.assign (wireRankExpr_evalB
      B t o σ ht ho htB hoB))

end MarketWireRankRAM
end FairDivision.FE.Hardness
