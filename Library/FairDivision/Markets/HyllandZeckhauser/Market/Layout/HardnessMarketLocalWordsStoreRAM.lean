import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketTagArrayPrefix
import ArithmeticPrograms.RAM.SparseSelectedMinorWordOutput
import Mathlib.Tactic

/-!
# Costed FE local-population array store

After the two local block sizes have been computed, this fixed command
stores them at the current vertex position and advances.  Both arrays
keep a completed-prefix invariant.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketLocalWordsStoreRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketTagArrayPrefix

/-- Store both local block sizes and advance one source vertex. -/
def storeLocalWords : Com :=
  .seq
    (.store "market.buyerLocal" (.var "market.v")
      (.var "market.bcount"))
    (.seq
      (.store "market.goodLocal" (.var "market.v")
        (.var "market.gcount"))
      (.assign "market.v"
        (.add (.var "market.v") (.lit 1))))

theorem storeLocalWords_run
    (buyers goods : List ℕ) (n : ℕ)
    (hbuyers : buyers.length = n)
    (hgoods : goods.length = n)
    (v : Fin n) (B : ℕ) (hnB : n < B)
    (hbB : buyers[v.val]'(by simpa [hbuyers] using v.isLt) < B)
    (hgB : goods[v.val]'(by simpa [hgoods] using v.isLt) < B)
    (σ : Env)
    (hv : σ.vars "market.v" = v.val)
    (hb : σ.vars "market.bcount" =
      buyers[v.val]'(by simpa [hbuyers] using v.isLt))
    (hg : σ.vars "market.gcount" =
      goods[v.val]'(by simpa [hgoods] using v.isLt))
    (hbp : PrefixFilled buyers
      (σ.arrs "market.buyerLocal") v.val)
    (hgp : PrefixFilled goods
      (σ.arrs "market.goodLocal") v.val) :
    ∃ τ, Run B storeLocalWords σ τ 10 ∧
      PrefixFilled buyers (τ.arrs "market.buyerLocal")
        (v.val + 1) ∧
      PrefixFilled goods (τ.arrs "market.goodLocal")
        (v.val + 1) ∧
      τ.vars "market.v" = v.val + 1 ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hvB : v.val < B := v.isLt.trans hnB
  have hidx : (Expr.var "market.v").evalB B σ =
      some v.val := by
    simpa only [hv] using
      (evalB_var (B := B) (σ := σ)
        (x := "market.v") (by simpa only [hv] using hvB))
  have hbEval : (Expr.var "market.bcount").evalB B σ =
      some (buyers[v.val]'(by simpa [hbuyers] using v.isLt)) := by
    simpa only [hb] using
      (evalB_var (B := B) (σ := σ)
        (x := "market.bcount")
        (by simpa only [hb] using hbB))
  have hiBuyer : v.val <
      (σ.arrs "market.buyerLocal").length := by
    have hlen := hbp.1
    omega
  let υ := σ.setArr "market.buyerLocal" v.val
    (buyers[v.val]'(by simpa [hbuyers] using v.isLt))
  have hrBuyer : Run B
      (.store "market.buyerLocal" (.var "market.v")
        (.var "market.bcount")) σ υ 3 := by
    simpa [υ, Expr.size] using
      (Run.store hidx hbEval hiBuyer)
  have hbpυ : PrefixFilled buyers
      (υ.arrs "market.buyerLocal") (v.val + 1) := by
    have hi : v.val < buyers.length := by
      simpa [hbuyers] using v.isLt
    simpa [υ, Env.setArr] using
      (PrefixFilled.step buyers
        (σ.arrs "market.buyerLocal") v.val hbp hi)
  have hvυ : υ.vars "market.v" = v.val := by
    simpa [υ] using hv
  have hidxυ : (Expr.var "market.v").evalB B υ =
      some v.val := by
    simpa only [hvυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "market.v") (by simpa only [hvυ] using hvB))
  have hgυ : υ.vars "market.gcount" =
      goods[v.val]'(by simpa [hgoods] using v.isLt) := by
    simpa [υ] using hg
  have hgEval : (Expr.var "market.gcount").evalB B υ =
      some (goods[v.val]'(by simpa [hgoods] using v.isLt)) := by
    simpa only [hgυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "market.gcount")
        (by simpa only [hgυ] using hgB))
  have hiGood : v.val <
      (υ.arrs "market.goodLocal").length := by
    rw [hrBuyer.frame_arr "market.goodLocal" (by decide)]
    have hlen := hgp.1
    omega
  let θ := υ.setArr "market.goodLocal" v.val
    (goods[v.val]'(by simpa [hgoods] using v.isLt))
  have hrGood : Run B
      (.store "market.goodLocal" (.var "market.v")
        (.var "market.gcount")) υ θ 3 := by
    simpa [θ, Expr.size] using
      (Run.store hidxυ hgEval hiGood)
  have hgpθ : PrefixFilled goods
      (θ.arrs "market.goodLocal") (v.val + 1) := by
    have hgpυ : PrefixFilled goods
        (υ.arrs "market.goodLocal") v.val := by
      rw [hrBuyer.frame_arr "market.goodLocal" (by decide)]
      exact hgp
    have hi : v.val < goods.length := by
      simpa [hgoods] using v.isLt
    simpa [θ, Env.setArr] using
      (PrefixFilled.step goods
        (υ.arrs "market.goodLocal") v.val hgpυ hi)
  have hbpθ : PrefixFilled buyers
      (θ.arrs "market.buyerLocal") (v.val + 1) := by
    rw [hrGood.frame_arr "market.buyerLocal" (by decide)]
    exact hbpυ
  have hvθ : θ.vars "market.v" = v.val := by
    simpa [θ] using hvυ
  have hnextB : v.val + 1 < B := by omega
  have hincEval :
      (Expr.add (.var "market.v") (.lit 1)).evalB B θ =
        some (v.val + 1) := by
    have hleft : (Expr.var "market.v").evalB B θ =
        some v.val := by
      simpa only [hvθ] using
        (evalB_var (B := B) (σ := θ)
          (x := "market.v") (by simpa only [hvθ] using hvB))
    have hright : (Expr.lit 1).evalB B θ = some 1 :=
      evalB_lit (by omega)
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) hleft hright
        (show Bop.add.apply v.val 1 < B by
          simpa only [Bop.apply_add] using hnextB))
  let τ := θ.setVar "market.v" (v.val + 1)
  have hrInc : Run B
      (.assign "market.v"
        (.add (.var "market.v") (.lit 1))) θ τ 4 := by
    simpa [τ, Expr.size] using (Run.assign hincEval)
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [storeLocalWords, Nat.add_assoc] using
      (hrBuyer.seq (hrGood.seq hrInc))
  · simpa [τ] using hbpθ
  · simpa [τ] using hgpθ
  · simp [τ, Env.setVar]
  · exact (hrInc.frame_inp (by decide)).trans
      ((hrGood.frame_inp (by decide)).trans
        (hrBuyer.frame_inp (by decide)))
  · exact (hrInc.out_eq (by decide)).trans
      ((hrGood.out_eq (by decide)).trans
        (hrBuyer.out_eq (by decide)))

end MarketLocalWordsStoreRAM
end FairDivision.FE.Hardness
