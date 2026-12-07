import Mathlib.Data.List.GetD
import FairDivision.Markets.HyllandZeckhauser.Market.Writer.HardnessMarketFlatSourceIndexRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketTagArrayPrefix
import ArithmeticPrograms.RAM.SparseSelectedMinorWordOutput
import Mathlib.Tactic

/-!
# One costed word of rectangular descriptor expansion

The fixed pass reads one word from a short buyer or good descriptor
array at the quotient or remainder address, writes it to the current
flat cell, and advances the cell cursor.  The same step works for all
five numeric fields.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketFlatWordStepRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketFlatSourceIndexRAM
open MarketRectangularWordIndex MarketTagArrayPrefix

/-- Expected flat words for a buyer-row or good-column field. -/
def _root_.FairDivision.FE.Hardness.MarketFlatSourceIndexRAM.Axis.targetWords (a : Axis)
    (source : List ℕ) (N : ℕ) : List ℕ :=
  match a with
  | .row => rowWords source N
  | .column => columnWords N source

theorem _root_.FairDivision.FE.Hardness.MarketFlatSourceIndexRAM.Axis.targetWords_length
    (a : Axis) (source : List ℕ) (N : ℕ)
    (hlen : source.length = N) :
    (a.targetWords source N).length = N * N := by
  cases a <;>
    simp [Axis.targetWords, rowWords_length,
      columnWords_length, hlen]

theorem _root_.FairDivision.FE.Hardness.MarketFlatSourceIndexRAM.Axis.targetWords_getD
    (a : Axis) (source : List ℕ) (N i : ℕ)
    (hlen : source.length = N)
    (hi : i < N * N) :
    (a.targetWords source N).getD i 0 =
      source.getD (a.index i N) 0 := by
  cases a with
  | row =>
      simpa [Axis.targetWords, Axis.index,
        hlen] using rowWords_getD source N i
          (by simpa [hlen] using hi)
  | column =>
      simpa [Axis.targetWords, Axis.index,
        hlen] using columnWords_getD N source i
          (by simpa [hlen] using hi)

/-- Read an indexed short word, store it in the flat array, advance. -/
def copyExpandedWord (a : Axis)
    (src dst : String) : Com :=
  .seq (.assign "descriptor.sourceIndex"
      (sourceIndexExpr a))
    (.seq (.assign "descriptor.value"
        (.get src (.var "descriptor.sourceIndex")))
      (.seq (.store dst (.var "market.cell")
          (.var "descriptor.value"))
        (.assign "market.cell"
          (.add (.var "market.cell") (.lit 1)))))

theorem copyExpandedWord_run
    (a : Axis) (src dst : String)
    (hsrcDst : src ≠ dst)
    (source : List ℕ) (N i B : ℕ)
    (hlen : source.length = N)
    (hNB : N * N < B)
    (hi : i < N * N)
    (hword : ∀ w ∈ source, w < B)
    (σ : Env)
    (hcell : σ.vars "market.cell" = i)
    (hsize : σ.vars "market.size" = N)
    (hsrc : σ.arrs src = source)
    (hprefix : PrefixFilled
      (a.targetWords source N) (σ.arrs dst) i) :
    ∃ τ,
      Run B (copyExpandedWord a src dst) σ τ
        (11 + (sourceIndexExpr a).size) ∧
      PrefixFilled (a.targetWords source N)
        (τ.arrs dst) (i + 1) ∧
      τ.vars "market.cell" = i + 1 ∧
      τ.arrs src = source ∧
      τ.vars "market.size" = N ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hNpos : 0 < N := by
    by_contra h
    have hz : N = 0 := by omega
    simp [hz] at hi
  have hNB' : N < B := by
    have hNle : N ≤ N * N := by
      nlinarith
    exact hNle.trans_lt hNB
  have hiB : i < B := hi.trans hNB
  have hidxB : a.index i N < B := by
    cases a with
    | row =>
        exact (Nat.div_le_self i N).trans_lt hiB
    | column =>
        exact (Nat.mod_lt i hNpos).trans hNB'
  have hidxLen : a.index i N < source.length := by
    rw [hlen]
    cases a with
    | row =>
        exact (Nat.div_lt_iff_lt_mul hNpos).2 hi
    | column =>
        exact Nat.mod_lt i hNpos
  have htargetLen :
      (a.targetWords source N).length = N * N :=
    a.targetWords_length source N hlen
  have hiTarget : i < (a.targetWords source N).length := by
    simpa [htargetLen] using hi
  have htargetValue :
      (a.targetWords source N)[i]'hiTarget =
        source[a.index i N]'hidxLen := by
    have hlookup := a.targetWords_getD
      source N i hlen hi
    rw [List.getD_eq_getElem _ _ hiTarget,
      List.getD_eq_getElem _ _ hidxLen] at hlookup
    exact hlookup
  have hwordB : source[a.index i N]'hidxLen < B :=
    hword _ (List.getElem_mem hidxLen)
  let υ := σ.setVar "descriptor.sourceIndex"
    (a.index i N)
  have hrIndex : Run B
      (.assign "descriptor.sourceIndex"
        (sourceIndexExpr a)) σ υ
          (1 + (sourceIndexExpr a).size) := by
    simpa [υ] using
      (Run.assign
        (sourceIndexExpr_evalB a B i N σ
          hcell hsize hiB hNB'))
  have hidxυ : υ.vars "descriptor.sourceIndex" =
      a.index i N := by
    simp [υ, Env.setVar]
  have hgetIdx :
      (Expr.var "descriptor.sourceIndex").evalB B υ =
        some (a.index i N) := by
    simpa only [hidxυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "descriptor.sourceIndex")
        (by simpa only [hidxυ] using hidxB))
  have hsrcυ : υ.arrs src = source := by
    simpa [υ] using hsrc
  have hget :
      (Expr.get src
        (.var "descriptor.sourceIndex")).evalB B υ =
          some (source[a.index i N]'hidxLen) := by
    apply evalB_get hgetIdx
    · simpa [hsrcυ] using
        (List.getElem?_eq_getElem hidxLen)
    · exact hwordB
  let θ := υ.setVar "descriptor.value"
    (source[a.index i N]'hidxLen)
  have hrRead : Run B
      (.assign "descriptor.value"
        (.get src (.var "descriptor.sourceIndex")))
      υ θ 3 := by
    simpa [θ, Expr.size] using
      (Run.assign hget)
  have hcellθ : θ.vars "market.cell" = i := by
    rw [hrRead.frame_var "market.cell" (by simp [Com.wvars])]
    rw [hrIndex.frame_var "market.cell" (by simp [Com.wvars])]
    exact hcell
  have hcellEval : (Expr.var "market.cell").evalB B θ =
      some i := by
    simpa only [hcellθ] using
      (evalB_var (B := B) (σ := θ)
        (x := "market.cell")
        (by simpa only [hcellθ] using hiB))
  have hvalueθ : θ.vars "descriptor.value" =
      source[a.index i N]'hidxLen := by
    simp [θ, Env.setVar]
  have hvalueEval :
      (Expr.var "descriptor.value").evalB B θ =
        some (source[a.index i N]'hidxLen) := by
    simpa only [hvalueθ] using
      (evalB_var (B := B) (σ := θ)
        (x := "descriptor.value")
        (by simpa only [hvalueθ] using hwordB))
  have hiArr : i < (θ.arrs dst).length := by
    rw [hrRead.frame_arr dst (by simp [Com.warrs])]
    rw [hrIndex.frame_arr dst (by simp [Com.warrs])]
    simpa [hprefix.1] using hiTarget
  let ρ := θ.setArr dst i
    (source[a.index i N]'hidxLen)
  have hrStore : Run B
      (.store dst (.var "market.cell")
        (.var "descriptor.value")) θ ρ 3 := by
    simpa [ρ, Expr.size] using
      (Run.store hcellEval hvalueEval hiArr)
  have hprefixρ : PrefixFilled
      (a.targetWords source N) (ρ.arrs dst) (i + 1) := by
    have hbefore : θ.arrs dst = σ.arrs dst := by
      rw [hrRead.frame_arr dst (by simp [Com.warrs])]
      exact hrIndex.frame_arr dst (by simp [Com.warrs])
    simpa [ρ, Env.setArr, hbefore, htargetValue] using
      (PrefixFilled.step
        (a.targetWords source N)
        (σ.arrs dst) i hprefix hiTarget)
  have hcellρ : ρ.vars "market.cell" = i := by
    simpa [ρ] using hcellθ
  have hnextB : i + 1 < B := by omega
  have hnext :
      (Expr.add (.var "market.cell") (.lit 1)).evalB B ρ =
        some (i + 1) := by
    have hleft : (Expr.var "market.cell").evalB B ρ =
        some i := by
      simpa only [hcellρ] using
        (evalB_var (B := B) (σ := ρ)
          (x := "market.cell")
          (by simpa only [hcellρ] using hiB))
    have hright : (Expr.lit 1).evalB B ρ = some 1 :=
      evalB_lit (by omega)
    simpa only [Bop.apply_add] using
      (evalB_bin hleft hright
        (show Bop.add.apply i 1 < B from hnextB))
  let τ := ρ.setVar "market.cell" (i + 1)
  have hrInc : Run B
      (.assign "market.cell"
        (.add (.var "market.cell") (.lit 1)))
      ρ τ 4 := by
    simpa [τ, Expr.size] using
      (Run.assign hnext)
  have hr := hrIndex.seq
    (hrRead.seq (hrStore.seq hrInc))
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have time : 1+(sourceIndexExpr a).size+(3+(3+4)) = 11+(sourceIndexExpr a).size := by omega
    exact time ▸ hr
  · simpa [τ] using hprefixρ
  · simp [τ, Env.setVar]
  · rw [hr.frame_arr src (by
      simp [Com.warrs,hsrcDst])]
    exact hsrc
  · rw [hr.frame_var "market.size" (by simp [Com.wvars])]
    exact hsize
  · exact hr.frame_inp (by simp [Com.reads])
  · exact hr.out_eq (by simp [Com.NoWrite])

end MarketFlatWordStepRAM
end FairDivision.FE.Hardness
