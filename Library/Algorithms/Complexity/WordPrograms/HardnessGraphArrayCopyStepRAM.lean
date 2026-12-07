import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketTagArrayPrefixCore
import ArithmeticPrograms.RAM.SparseSelectedMinorWordOutput
import Mathlib.Tactic

/-!
# Fixed array-copy step for FE source reduction

The transpose and degree phases reuse the same fixed row-scanning
program. This one-cell copier moves a represented numeric array into
the scanner's working array without changing the source.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace GraphArrayCopyStepRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketTagArrayPrefix

/-- Copy one source word and advance the generic cursor. -/
def copyStep (src dst : String) : Com :=
  .seq
    (.store dst (.var "copy.i")
      (.get src (.var "copy.i")))
    (.assign "copy.i"
      (.add (.var "copy.i") (.lit 1)))

theorem copyStep_run
    (src dst : String) (hneq : src ≠ dst)
    (target : List ℕ)
    (i : Fin target.length) (B : ℕ)
    (hNB : target.length < B)
    (hword : ∀ w ∈ target, w < B)
    (σ : Env)
    (hi : σ.vars "copy.i" = i.val)
    (hsrc : σ.arrs src = target)
    (hprefix : PrefixFilled target (σ.arrs dst) i.val) :
    ∃ τ, Run B (copyStep src dst) σ τ 8 ∧
      PrefixFilled target (τ.arrs dst) (i.val + 1) ∧
      τ.vars "copy.i" = i.val + 1 ∧
      τ.arrs src = target ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hiB : i.val < B := i.isLt.trans hNB
  have hidx : (Expr.var "copy.i").evalB B σ =
      some i.val := by
    simpa only [hi] using
      (evalB_var (B := B) (σ := σ)
        (x := "copy.i") (by simpa only [hi] using hiB))
  have hget : (σ.arrs src)[i.val]? =
      some target[i.val] := by
    rw [hsrc]
    exact List.getElem?_eq_getElem i.isLt
  have hwB : target[i.val] < B :=
    hword _ (List.getElem_mem i.isLt)
  have hvalue :
      (Expr.get src (.var "copy.i")).evalB B σ =
        some target[i.val] :=
    evalB_get hidx hget hwB
  have hiDst : i.val < (σ.arrs dst).length := by
    simpa [hprefix.1] using i.isLt
  let υ := σ.setArr dst i.val target[i.val]
  have hrStore : Run B
      (.store dst (.var "copy.i")
        (.get src (.var "copy.i")))
      σ υ 4 := by
    simpa [υ, Expr.size] using
      (Run.store hidx hvalue hiDst)
  have hsrcυ : υ.arrs src = target := by
    rw [hrStore.frame_arr src (by
      simpa only [Com.warrs, List.mem_singleton] using hneq)]
    exact hsrc
  have hprefixυ : PrefixFilled target
      (υ.arrs dst) (i.val + 1) := by
    simpa [υ, Env.setArr] using
      (PrefixFilled.step target (σ.arrs dst)
        i.val hprefix i.isLt)
  have hiυ : υ.vars "copy.i" = i.val := by
    simpa [υ] using hi
  have hnextB : i.val + 1 < B := by omega
  have hnext :
      (Expr.add (.var "copy.i") (.lit 1)).evalB B υ =
        some (i.val + 1) := by
    have hleft : (Expr.var "copy.i").evalB B υ =
        some i.val := by
      simpa only [hiυ] using
        (evalB_var (B := B) (σ := υ)
          (x := "copy.i") (by simpa only [hiυ] using hiB))
    have hright : (Expr.lit 1).evalB B υ = some 1 :=
      evalB_lit (by omega)
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) hleft hright
        (by simpa only [Bop.apply_add] using hnextB))
  let τ := υ.setVar "copy.i" (i.val + 1)
  have hrInc : Run B
      (.assign "copy.i"
        (.add (.var "copy.i") (.lit 1)))
      υ τ 4 := by
    simpa [τ, Expr.size] using (Run.assign hnext)
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [copyStep] using hrStore.seq hrInc
  · simpa [τ] using hprefixυ
  · simp [τ, Env.setVar]
  · simpa [τ] using hsrcυ
  · exact (hrInc.frame_inp (by decide)).trans
      (hrStore.frame_inp (by simp [Com.reads]))
  · exact (hrInc.out_eq (by decide)).trans
      (hrStore.out_eq (by simp [Com.NoWrite]))

end GraphArrayCopyStepRAM
end FairDivision.FE.Hardness
