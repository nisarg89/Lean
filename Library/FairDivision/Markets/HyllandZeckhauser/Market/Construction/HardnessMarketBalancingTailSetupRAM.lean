import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketBalancingTailWords
import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketBlockPrefixWords
import ArithmeticPrograms.RAM.SparseSelectedMinorWordOutput
import Mathlib.Tactic

/-!
# Registers for the balancing-good suffix

The listed-good prefix array supplies the first balancing column. The
market size and source-vertex count were already computed by the market
preprocessor. This fixed program loads the three registers expected by
the constant block writer.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketBalancingTailSetupRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketBlockPrefixWords

def prepareKindTail : Com :=
  .seq (.assign "descriptor.i"
      (.get "market.goodPrefix" (.var "market.count")))
    (.seq (.assign "descriptor.end" (.var "market.size"))
      (.assign "descriptor.value" (.lit 5)))

def prepareOwnerTail : Com :=
  .seq (.assign "descriptor.i"
      (.get "market.goodPrefix" (.var "market.count")))
    (.assign "descriptor.value" (.var "market.count"))

theorem prepareKindTail_run
    (localCounts : List ℕ) (B N : ℕ)
    (hcount : localCounts.length < B)
    (hstart : prefixSum localCounts localCounts.length < B)
    (hsize : N < B) (hfive : 5 < B)
    (σ : Env)
    (hindex : σ.vars "market.count" = localCounts.length)
    (hprefix : σ.arrs "market.goodPrefix" =
      prefixWords localCounts)
    (hmarket : σ.vars "market.size" = N) :
    ∃ τ, Run B prepareKindTail σ τ 7 ∧
      τ.vars "descriptor.i" =
        prefixSum localCounts localCounts.length ∧
      τ.vars "descriptor.end" = N ∧
      τ.vars "descriptor.value" = 5 ∧
      τ.vars "market.count" = localCounts.length ∧
      τ.arrs "market.goodPrefix" = prefixWords localCounts ∧
      τ.vars "market.size" = N ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hidx : (Expr.var "market.count").evalB B σ =
      some localCounts.length := by
    simpa only [hindex] using
      (evalB_var (B := B) (σ := σ)
        (x := "market.count")
        (by simpa only [hindex] using hcount))
  have hget : (Expr.get "market.goodPrefix"
      (.var "market.count")).evalB B σ =
        some (prefixSum localCounts localCounts.length) := by
    apply evalB_get hidx _ hstart
    rw [hprefix]
    have hlt : localCounts.length < (prefixWords localCounts).length := by
      simp [prefixWords_length]
    rw [List.getElem?_eq_getElem hlt]
    exact congrArg some (prefixWords_at localCounts ⟨localCounts.length, Nat.lt_succ_self _⟩)
  let υ := σ.setVar "descriptor.i"
    (prefixSum localCounts localCounts.length)
  have hrI : Run B
      (.assign "descriptor.i"
        (.get "market.goodPrefix" (.var "market.count")))
      σ υ 3 := by
    simpa [υ, Expr.size] using (Run.assign hget)
  have hsizeυ : υ.vars "market.size" = N := by
    rw [hrI.frame_var "market.size" (by decide)]
    exact hmarket
  have hsizeEval : (Expr.var "market.size").evalB B υ =
      some N := by
    simpa only [hsizeυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "market.size")
        (by simpa only [hsizeυ] using hsize))
  let θ := υ.setVar "descriptor.end" N
  have hrEnd : Run B
      (.assign "descriptor.end" (.var "market.size"))
      υ θ 2 := by
    simpa [θ, Expr.size] using (Run.assign hsizeEval)
  have hfiveEval : (Expr.lit 5).evalB B θ = some 5 :=
    evalB_lit hfive
  let τ := θ.setVar "descriptor.value" 5
  have hrValue : Run B
      (.assign "descriptor.value" (.lit 5)) θ τ 2 := by
    simpa [τ, Expr.size] using (Run.assign hfiveEval)
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [prepareKindTail] using
      hrI.seq (hrEnd.seq hrValue)
  · simp [τ, θ, υ, Env.setVar]
  · simp [τ, θ, Env.setVar]
  · simp [τ, Env.setVar]
  · rw [hrValue.frame_var "market.count" (by decide)]
    rw [hrEnd.frame_var "market.count" (by decide)]
    rw [hrI.frame_var "market.count" (by decide)]
    exact hindex
  · rw [hrValue.frame_arr "market.goodPrefix" (by decide)]
    rw [hrEnd.frame_arr "market.goodPrefix" (by decide)]
    rw [hrI.frame_arr "market.goodPrefix" (by decide)]
    exact hprefix
  · rw [hrValue.frame_var "market.size" (by decide)]
    rw [hrEnd.frame_var "market.size" (by decide)]
    exact hsizeυ
  · exact (hrValue.frame_inp (by decide)).trans
      ((hrEnd.frame_inp (by decide)).trans
        (hrI.frame_inp (by decide)))
  · exact (hrValue.out_eq (by decide)).trans
      ((hrEnd.out_eq (by decide)).trans
        (hrI.out_eq (by decide)))

theorem prepareOwnerTail_run
    (localCounts : List ℕ) (B : ℕ)
    (hcount : localCounts.length < B)
    (hstart : prefixSum localCounts localCounts.length < B)
    (σ : Env)
    (hindex : σ.vars "market.count" = localCounts.length)
    (hprefix : σ.arrs "market.goodPrefix" =
      prefixWords localCounts) :
    ∃ τ, Run B prepareOwnerTail σ τ 5 ∧
      τ.vars "descriptor.i" =
        prefixSum localCounts localCounts.length ∧
      τ.vars "descriptor.value" = localCounts.length ∧
      τ.vars "market.count" = localCounts.length ∧
      τ.arrs "market.goodPrefix" = prefixWords localCounts ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hidx : (Expr.var "market.count").evalB B σ =
      some localCounts.length := by
    simpa only [hindex] using
      (evalB_var (B := B) (σ := σ)
        (x := "market.count")
        (by simpa only [hindex] using hcount))
  have hget : (Expr.get "market.goodPrefix"
      (.var "market.count")).evalB B σ =
        some (prefixSum localCounts localCounts.length) := by
    apply evalB_get hidx _ hstart
    rw [hprefix]
    have hlt : localCounts.length < (prefixWords localCounts).length := by
      simp [prefixWords_length]
    rw [List.getElem?_eq_getElem hlt]
    exact congrArg some (prefixWords_at localCounts ⟨localCounts.length, Nat.lt_succ_self _⟩)
  let υ := σ.setVar "descriptor.i"
    (prefixSum localCounts localCounts.length)
  have hrI : Run B
      (.assign "descriptor.i"
        (.get "market.goodPrefix" (.var "market.count")))
      σ υ 3 := by
    simpa [υ, Expr.size] using (Run.assign hget)
  have hcountυ : υ.vars "market.count" =
      localCounts.length := by
    rw [hrI.frame_var "market.count" (by decide)]
    exact hindex
  have hvalue : (Expr.var "market.count").evalB B υ =
      some localCounts.length := by
    simpa only [hcountυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "market.count")
        (by simpa only [hcountυ] using hcount))
  let τ := υ.setVar "descriptor.value" localCounts.length
  have hrValue : Run B
      (.assign "descriptor.value" (.var "market.count"))
      υ τ 2 := by
    simpa [τ, Expr.size] using (Run.assign hvalue)
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [prepareOwnerTail] using hrI.seq hrValue
  · simp [τ, υ, Env.setVar]
  · simp [τ, Env.setVar]
  · rw [hrValue.frame_var "market.count" (by decide)]
    exact hcountυ
  · rw [hrValue.frame_arr "market.goodPrefix" (by decide)]
    rw [hrI.frame_arr "market.goodPrefix" (by decide)]
    exact hprefix
  · exact (hrValue.frame_inp (by decide)).trans
      (hrI.frame_inp (by decide))
  · exact (hrValue.out_eq (by decide)).trans
      (hrI.out_eq (by decide))

end MarketBalancingTailSetupRAM
end FairDivision.FE.Hardness
