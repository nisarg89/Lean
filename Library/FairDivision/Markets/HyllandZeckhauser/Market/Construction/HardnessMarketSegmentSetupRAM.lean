import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketBlockPrefixWords
import ArithmeticPrograms.RAM.SparseSelectedMinorWordOutput
import Mathlib.Tactic

/-!
# Load the next global descriptor block boundary

The local writer's graph-vertex cursor indexes the already computed
market prefix and local-population arrays. Two fixed IMP+ assignments
load the global start and the number of logical local entries before
the segment-copy pass.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketSegmentSetupRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketBlockPrefixWords

def loadSegment (prefixName localName : String) : Com :=
  .seq
    (.assign "segment.base"
      (.get prefixName (.var "market.v")))
    (.assign "segment.count"
      (.get localName (.var "market.v")))

theorem loadSegment_run
    (prefixName localName : String)
    (counts : List ℕ) (v : Fin counts.length)
    (B : ℕ)
    (hN : counts.length + 1 < B)
    (hTotal : prefixSum counts counts.length < B)
    (σ : Env)
    (hv : σ.vars "market.v" = v.val)
    (hprefix : σ.arrs prefixName = prefixWords counts)
    (hlocal : σ.arrs localName = counts) :
    ∃ τ, Run B (loadSegment prefixName localName)
      σ τ 6 ∧
      τ.vars "segment.base" = prefixSum counts v.val ∧
      τ.vars "segment.count" = counts[v.val] ∧
      τ.vars "market.v" = v.val ∧
      τ.arrs prefixName = prefixWords counts ∧
      τ.arrs localName = counts ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hvB : v.val < B := by omega
  have hidx : (Expr.var "market.v").evalB B σ =
      some v.val := by
    simpa only [hv] using
      (evalB_var (B := B) (σ := σ)
        (x := "market.v")
        (by simpa only [hv] using hvB))
  have hprefixValue :
      (σ.arrs prefixName)[v.val]? =
        some (prefixSum counts v.val) := by
    rw [hprefix]
    have hlt : v.val < (prefixWords counts).length := by
      simp [prefixWords_length]
    rw [List.getElem?_eq_getElem hlt]
    congr 1
    exact prefixWords_at counts ⟨v.val, v.isLt.trans (Nat.lt_succ_self _)⟩
  have hbaseB : prefixSum counts v.val < B :=
    (prefixSum_mono counts
      (Nat.le_of_lt v.isLt)).trans_lt hTotal
  have hgetBase :
      (Expr.get prefixName (.var "market.v")).evalB B σ =
        some (prefixSum counts v.val) :=
    evalB_get hidx hprefixValue hbaseB
  let υ := σ.setVar "segment.base"
    (prefixSum counts v.val)
  have hrBase : Run B
      (.assign "segment.base"
        (.get prefixName (.var "market.v")))
      σ υ 3 := by
    simpa [υ, Expr.size] using
      (Run.assign hgetBase)
  have hvυ : υ.vars "market.v" = v.val := by
    simpa [υ, Env.setVar] using hv
  have hidxυ : (Expr.var "market.v").evalB B υ =
      some v.val := by
    simpa only [hvυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "market.v")
        (by simpa only [hvυ] using hvB))
  have hlocalυ : υ.arrs localName = counts := by
    simpa [υ] using hlocal
  have hlocalValue :
      (υ.arrs localName)[v.val]? = some counts[v.val] := by
    rw [hlocalυ]
    exact List.getElem?_eq_getElem v.isLt
  have hcountB : counts[v.val] < B :=
    localWords_bounded counts B hTotal
      _ (List.getElem_mem v.isLt)
  have hgetCount :
      (Expr.get localName (.var "market.v")).evalB B υ =
        some counts[v.val] :=
    evalB_get hidxυ hlocalValue hcountB
  let τ := υ.setVar "segment.count" counts[v.val]
  have hrCount : Run B
      (.assign "segment.count"
        (.get localName (.var "market.v")))
      υ τ 3 := by
    simpa [τ, Expr.size] using
      (Run.assign hgetCount)
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [loadSegment] using hrBase.seq hrCount
  · simp [τ, υ, Env.setVar]
  · simp [τ, Env.setVar]
  · simpa [τ] using hvυ
  · simpa [τ, υ] using hprefix
  · simpa [τ] using hlocalυ
  · rfl
  · rfl

end MarketSegmentSetupRAM
end FairDivision.FE.Hardness
