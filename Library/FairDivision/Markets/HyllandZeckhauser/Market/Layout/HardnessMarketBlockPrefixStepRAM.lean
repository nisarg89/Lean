import Mathlib.Data.List.GetD
import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketBlockPrefixWords
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketTagArrayPrefix
import ArithmeticPrograms.RAM.SparseSelectedMinorWordOutput
import Mathlib.Tactic

/-!
# One costed FE market-block prefix step

At vertex `i`, the machine stores the current prefix, adds its local
population, and advances. The prefix array is correct on every
completed position.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketBlockPrefixStepRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketTagArrayPrefix MarketBlockPrefixWords

/-- Store the current prefix and add one populations block size. -/
def prefixStep : Com :=
  .seq
    (.store "market.prefix" (.var "market.i")
      (.var "market.acc"))
    (.seq
      (.assign "market.acc"
        (.add (.var "market.acc")
          (.get "market.local" (.var "market.i"))))
      (.assign "market.i"
        (.add (.var "market.i") (.lit 1))))

theorem prefixStep_run
    (populations : List ℕ) (i : Fin populations.length)
    (B : ℕ)
    (hN : populations.length + 1 < B)
    (hTotal : prefixSum populations populations.length < B)
    (σ : Env)
    (hi : σ.vars "market.i" = i.val)
    (hacc : σ.vars "market.acc" = prefixSum populations i.val)
    (hlocal : σ.arrs "market.local" = populations)
    (hprefix : PrefixFilled (prefixWords populations)
      (σ.arrs "market.prefix") i.val) :
    ∃ τ, Run B prefixStep σ τ 12 ∧
      PrefixFilled (prefixWords populations)
        (τ.arrs "market.prefix") (i.val + 1) ∧
      τ.vars "market.i" = i.val + 1 ∧
      τ.vars "market.acc" = prefixSum populations (i.val + 1) ∧
      τ.arrs "market.local" = populations ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hiB : i.val < B := by omega
  have haccB : prefixSum populations i.val < B :=
    (prefixSum_mono populations (Nat.le_of_lt i.isLt)).trans_lt
      hTotal
  have hnextB : prefixSum populations (i.val + 1) < B :=
    (prefixSum_mono populations (by omega)).trans_lt hTotal
  have hidx : (Expr.var "market.i").evalB B σ =
      some i.val := by
    simpa only [hi] using
      (evalB_var (B := B) (σ := σ)
        (x := "market.i") (by simpa only [hi] using hiB))
  have haccEval : (Expr.var "market.acc").evalB B σ =
      some (prefixSum populations i.val) := by
    simpa only [hacc] using
      (evalB_var (B := B) (σ := σ)
        (x := "market.acc") (by simpa only [hacc] using haccB))
  have hiPrefix : i.val <
      (σ.arrs "market.prefix").length := by
    have hlen := hprefix.1
    simp only [prefixWords_length] at hlen
    omega
  let υ := σ.setArr "market.prefix" i.val
    (prefixSum populations i.val)
  have hrStore : Run B
      (.store "market.prefix" (.var "market.i")
        (.var "market.acc")) σ υ 3 := by
    simpa [υ, Expr.size] using
      (Run.store hidx haccEval hiPrefix)
  have htarget :
      (prefixWords populations)[i.val]'(by
        simpa [prefixWords_length] using
          (show i.val < populations.length + 1 by omega)) =
        prefixSum populations i.val := by
    simpa using prefixWords_at populations
      ⟨i.val, by omega⟩
  have hprefixυ : PrefixFilled (prefixWords populations)
      (υ.arrs "market.prefix") (i.val + 1) := by
    have hlt : i.val < (prefixWords populations).length := by simp [prefixWords_length]
    have hstep := PrefixFilled.step
      (prefixWords populations)
      (σ.arrs "market.prefix") i.val hprefix hlt
    simpa [υ, Env.setArr, htarget] using hstep
  have hiυ : υ.vars "market.i" = i.val := by
    simpa [υ] using hi
  have haccυ : υ.vars "market.acc" =
      prefixSum populations i.val := by
    simpa [υ] using hacc
  have hlocalυ : υ.arrs "market.local" = populations := by
    rw [hrStore.frame_arr "market.local" (by decide)]
    exact hlocal
  have hidxυ : (Expr.var "market.i").evalB B υ =
      some i.val := by
    simpa only [hiυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "market.i") (by simpa only [hiυ] using hiB))
  have hgetSome : (υ.arrs "market.local")[i.val]? =
      some populations[i.val] := by
    rw [hlocalυ]
    exact List.getElem?_eq_getElem i.isLt
  have hlocalWordB : populations[i.val] < B := by
    have hsum := prefixSum_succ populations i.val
    rw [List.getD_eq_getElem _ _ i.isLt] at hsum
    omega
  have hgetEval :
      (Expr.get "market.local" (.var "market.i")).evalB B υ =
        some populations[i.val] :=
    evalB_get hidxυ hgetSome hlocalWordB
  have haccυEval : (Expr.var "market.acc").evalB B υ =
      some (prefixSum populations i.val) := by
    simpa only [haccυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "market.acc")
        (by simpa only [haccυ] using haccB))
  have hnextEval :
      (Expr.add (.var "market.acc")
        (.get "market.local" (.var "market.i"))).evalB B υ =
        some (prefixSum populations (i.val + 1)) := by
    have hsum := prefixSum_succ populations i.val
    rw [List.getD_eq_getElem _ _ i.isLt] at hsum
    rw [hsum]
    simpa only [Bop.apply_add] using
      (evalB_bin haccυEval hgetEval
        (show Bop.add.apply (prefixSum populations i.val)
            populations[i.val] < B by
          simpa only [Bop.apply_add, ← hsum] using hnextB))
  let θ := υ.setVar "market.acc"
    (prefixSum populations (i.val + 1))
  have hrAcc : Run B
      (.assign "market.acc"
        (.add (.var "market.acc")
          (.get "market.local" (.var "market.i"))))
      υ θ 5 := by
    simpa [θ, Expr.size] using (Run.assign hnextEval)
  have hiθ : θ.vars "market.i" = i.val := by
    simpa [θ, Env.setVar] using hiυ
  have hiNextB : i.val + 1 < B := by omega
  have hincEval :
      (Expr.add (.var "market.i") (.lit 1)).evalB B θ =
        some (i.val + 1) := by
    have hleft : (Expr.var "market.i").evalB B θ =
        some i.val := by
      simpa only [hiθ] using
        (evalB_var (B := B) (σ := θ)
          (x := "market.i") (by simpa only [hiθ] using hiB))
    have hright : (Expr.lit 1).evalB B θ = some 1 :=
      evalB_lit (by omega)
    simpa only [Bop.apply_add] using
      (evalB_bin hleft hright
        (show Bop.add.apply i.val 1 < B by
          simpa only [Bop.apply_add] using hiNextB))
  let τ := θ.setVar "market.i" (i.val + 1)
  have hrInc : Run B
      (.assign "market.i"
        (.add (.var "market.i") (.lit 1))) θ τ 4 := by
    simpa [τ, Expr.size] using (Run.assign hincEval)
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [prefixStep, Nat.add_assoc] using
      (hrStore.seq (hrAcc.seq hrInc))
  · simpa [τ, θ] using hprefixυ
  · simp [τ, Env.setVar]
  · simp [τ, θ, Env.setVar]
  · simpa [τ, θ] using hlocalυ
  · exact (hrInc.frame_inp (by decide)).trans
      ((hrAcc.frame_inp (by decide)).trans
        (hrStore.frame_inp (by decide)))
  · exact (hrInc.out_eq (by decide)).trans
      ((hrAcc.out_eq (by decide)).trans
        (hrStore.out_eq (by decide)))

end MarketBlockPrefixStepRAM
end FairDivision.FE.Hardness
