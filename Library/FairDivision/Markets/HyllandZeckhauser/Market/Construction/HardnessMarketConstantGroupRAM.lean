import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketGroupCountAssignRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketConstantBlockRAM
import Mathlib.Tactic

/-!
# One complete constant-valued FE descriptor group

A group phase computes its manuscript population, sets the exclusive
end address, and fills one descriptor field across that interval.  The
next phase starts at the returned cursor.  This is shared by the five
good roles and all non-wire buyer fields.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketConstantGroupRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketGroupCountExpr MarketGroupCountAssignRAM
open MarketConstantBlockRAM MarketTagArrayPrefix
open MarketLocalCountExpr

/-- Compute the exclusive end of the current role group. -/
def assignBlockEnd : Com :=
  .assign "descriptor.end"
    (.add (.var "descriptor.i")
      (.var "descriptor.size"))

theorem assignBlockEnd_run
    (B start count : ℕ) (σ : Env)
    (hstart : σ.vars "descriptor.i" = start)
    (hcount : σ.vars "descriptor.size" = count)
    (hB : start + count < B) :
    Run B assignBlockEnd σ
      (σ.setVar "descriptor.end" (start + count)) 4 := by
  have hleft : (Expr.var "descriptor.i").evalB B σ =
      some start := by
    simpa only [hstart] using
      (evalB_var (B := B) (σ := σ)
        (x := "descriptor.i")
        (by simpa only [hstart] using
          (show start < B by omega)))
  have hright : (Expr.var "descriptor.size").evalB B σ =
      some count := by
    simpa only [hcount] using
      (evalB_var (B := B) (σ := σ)
        (x := "descriptor.size")
        (by simpa only [hcount] using
          (show count < B by omega)))
  have heval :
      (Expr.add (.var "descriptor.i")
        (.var "descriptor.size")).evalB B σ =
          some (start + count) := by
    exact evalB_bin (op := .add) hleft hright hB
  simpa [assignBlockEnd, Expr.size] using
    (Run.assign heval)

/-- Population, end address, and constant array scan. -/
def writeConstantGroup
    (s : ThresholdMarketScale) (g : Group)
    (dst : String) : Com :=
  .seq (assignGroupSize s g)
    (.seq assignBlockEnd (fillConstantBlock dst))

theorem writeConstantGroup_run
    (s : ThresholdMarketScale) (g : Group)
    (dst : String) (target : List ℕ)
    (start value B h o : ℕ)
    (hN : target.length < B)
    (hlimit : start + g.count s h o ≤ target.length)
    (hvalueB : value < B)
    (hblock : ∀ (i : ℕ)
      (hstart : start ≤ i)
      (hfinish : i < start + g.count s h o),
      target[i]'(by omega) = value)
    (σ : Env)
    (hcursor : σ.vars "descriptor.i" = start)
    (hvalue : σ.vars "descriptor.value" = value)
    (hh : σ.vars "market.indeg" = h)
    (ho : σ.vars "market.outdeg" = o)
    (hh2 : h ≤ 2) (ho2 : o ≤ 2)
    (hUniform : uniformCountBound s ≤ B)
    (hprefix : PrefixFilled target
      (σ.arrs dst) start) :
    ∃ τ,
      Run B (writeConstantGroup s g dst) σ τ
        ((1 + (g.expr s).size) + 4 +
          (11 * g.count s h o + 4)) ∧
      PrefixFilled target (τ.arrs dst)
        (start + g.count s h o) ∧
      τ.vars "descriptor.i" =
        start + g.count s h o ∧
      τ.vars "market.indeg" = h ∧
      τ.vars "market.outdeg" = o ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  obtain ⟨υ, hrSize, hsizeυ,
    hhυ, hoυ, harrυ, hinυ, houtυ⟩ :=
    assignGroupSize_run s g B h o σ
      hh ho hh2 ho2 hUniform
  have hcursorυ : υ.vars "descriptor.i" =
      start := by
    rw [hrSize.frame_var "descriptor.i" (by
      change "descriptor.i" ∉ (["descriptor.size"] : List String)
      decide)]
    exact hcursor
  have hvalueυ : υ.vars "descriptor.value" =
      value := by
    rw [hrSize.frame_var "descriptor.value" (by
      change "descriptor.value" ∉ (["descriptor.size"] : List String)
      decide)]
    exact hvalue
  have hprefixυ : PrefixFilled target
      (υ.arrs dst) start := by
    rw [harrυ]
    exact hprefix
  let θ := υ.setVar "descriptor.end"
    (start + g.count s h o)
  have hrEnd : Run B assignBlockEnd υ θ 4 := by
    simpa [θ] using
      (assignBlockEnd_run B start
        (g.count s h o) υ hcursorυ hsizeυ
        (hlimit.trans_lt hN))
  have hprefixθ : PrefixFilled target
      (θ.arrs dst) start := by
    simpa [θ] using hprefixυ
  have hcursorθ : θ.vars "descriptor.i" =
      start := by
    simpa [θ, Env.setVar] using hcursorυ
  have hvalueθ : θ.vars "descriptor.value" =
      value := by
    simpa [θ, Env.setVar] using hvalueυ
  obtain ⟨τ, hrFill, hprefixτ,
    hcursorτ, _, _, hinτ, houtτ⟩ :=
    (fillConstantBlock_spec dst target start
      (start + g.count s h o) value B
      hN (by omega) hlimit hvalueB
      (fun i hi hj => hblock i hi hj)) θ
      ⟨hprefixθ, hcursorθ, by simp [θ, Env.setVar],
        hvalueθ⟩
  have hhτ : τ.vars "market.indeg" = h := by
    rw [hrFill.frame_var "market.indeg" (by
      change "market.indeg" ∉ (["descriptor.i"] : List String)
      decide)]
    rw [hrEnd.frame_var "market.indeg" (by decide)]
    exact hhυ
  have hoτ : τ.vars "market.outdeg" = o := by
    rw [hrFill.frame_var "market.outdeg" (by
      change "market.outdeg" ∉ (["descriptor.i"] : List String)
      decide)]
    rw [hrEnd.frame_var "market.outdeg" (by decide)]
    exact hoυ
  refine ⟨τ, ?_, hprefixτ,
    hcursorτ, hhτ, hoτ, ?_, ?_⟩
  · simpa [writeConstantGroup, Nat.add_assoc,
      Nat.add_sub_cancel_left] using
      (hrSize.seq (hrEnd.seq hrFill))
  · exact hinτ.trans
      ((hrEnd.frame_inp (by decide)).trans hinυ)
  · exact houtτ.trans
      ((hrEnd.out_eq (by decide)).trans houtυ)

end MarketConstantGroupRAM
end FairDivision.FE.Hardness
