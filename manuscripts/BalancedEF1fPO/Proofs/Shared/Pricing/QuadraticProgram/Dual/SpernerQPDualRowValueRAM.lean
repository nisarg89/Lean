import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Dual.SpernerQPDualRowIndexRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPPointCoordinateCasesRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Dual.SpernerQPSlackCombineRAM
import Mathlib.Tactic

/-!
# Costed dual-row value at the canonicalized FE query point

The dual inequality's left side is `ξᵢ + p_g`.  The row-major index
command supplies `i,g`; the two exact coordinate readers feed the
scratch-safe rational addition command.  No auxiliary positive-part
coordinate participates in this family.


-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FairDivision.FE.SpernerQPDualRowValueRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.FE
open SpernerQPBaseRowEndpointsRAM

private def State (q : SpernerQPPaddedKKTQuery)
    (i : Fin q.n) (g : Fin q.m) (σ : Env) : Prop :=
  q.Represented σ ∧ σ.vars "base.agent" = i.val ∧
    σ.vars "base.good" = g.val

private def saved := "slack.rhs"

def selectDualRowValue : Com :=
  .seq SpernerQPDualRowIndexRAM.setDualRowIndices
    (SpernerQPSlackCombineRAM.combineSlack
      (SpernerQPPointCoordinateRAM.loadAt "fe.xi" "base.agent")
      (SpernerQPPointCoordinateRAM.loadAt "fe.price" "base.good"))

private theorem query_frame {B K : ℕ} {c : Com}
    {σ τ : Env} (q : SpernerQPPaddedKKTQuery)
    (h : q.Represented σ) (hr : Run B c σ τ K)
    (hf : ∀ f ∈ ["fe.n", "fe.m", "fe.D", "fe.C"],
      f ∉ c.wvars) (ha : c.warrs = []) : q.Represented τ :=
  q.represented_frame h hr hf (by
    intro a ha' suffix hs
    rw [ha]
    simp)

private theorem saved_frame {B K : ℕ} {c : Com}
    {σ τ : Env} (v : ℚ) (h : Value saved v σ)
    (hr : Run B c σ τ K)
    (hf : ∀ suffix ∈ [".s", ".n", ".d"],
      saved ++ suffix ∉ c.wvars) : Value saved v τ := by
  simpa only [Value,
    hr.frame_var (saved ++ ".s") (hf ".s" (by simp)),
    hr.frame_var (saved ++ ".n") (hf ".n" (by simp)),
    hr.frame_var (saved ++ ".d") (hf ".d" (by simp))] using h

theorem selectDualRowValue_spec (B M : ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (r : Fin (q.n * q.m))
    (hRows : spernerQPRowCount q.n q.m < B)
    (hWord : 2 * M ^ 2 + 3 < B)
    (hxi : Height (q.x.xi ⟨r.val / q.m, by
      have hm : 0 < q.m := by
        by_contra h
        have hz : q.m = 0 := by omega
        simpa [hz] using r.isLt
      apply (Nat.div_lt_iff_lt_mul hm).2
      simpa [Nat.mul_comm] using r.isLt⟩) M)
    (hprice : Height (q.x.price ⟨r.val % q.m, by
      have hm : 0 < q.m := by
        by_contra h
        have hz : q.m = 0 := by omega
        simpa [hz] using r.isLt
      exact Nat.mod_lt _ hm⟩) M) :
    Spec B
      (fun σ => q.Represented σ ∧ Endpoints q.n q.m σ ∧
        σ.vars "base.row" = r.val)
      selectDualRowValue
      (fun _ τ => FractionOutput
        (q.x.xi ⟨r.val / q.m, by
          have hm : 0 < q.m := by
            by_contra h
            have hz : q.m = 0 := by omega
            simpa [hz] using r.isLt
          apply (Nat.div_lt_iff_lt_mul hm).2
          simpa [Nat.mul_comm] using r.isLt⟩ +
          q.x.price ⟨r.val % q.m, by
            have hm : 0 < q.m := by
              by_contra h
              have hz : q.m = 0 := by omega
              simpa [hz] using r.isLt
            exact Nat.mod_lt _ hm⟩) τ)
      (72 * M.size + 168) := by
  have hm : 0 < q.m := by
    by_contra h
    have hz : q.m = 0 := by omega
    simpa [hz] using r.isLt
  have hi : r.val / q.m < q.n := by
    apply (Nat.div_lt_iff_lt_mul hm).2
    simpa [Nat.mul_comm] using r.isLt
  have hg : r.val % q.m < q.m := Nat.mod_lt _ hm
  let i : Fin q.n := ⟨r.val / q.m, hi⟩
  let g : Fin q.m := ⟨r.val % q.m, hg⟩
  have hxi' : Height (q.x.xi i) M := by
    simpa only [i] using hxi
  have hprice' : Height (q.x.price g) M := by
    simpa only [g] using hprice
  have h1 : 1 < B := by nlinarith
  have hMB : M < B := by nlinarith
  have hiB : i.val < B := i.isLt.trans (by
    dsimp [spernerQPRowCount] at hRows
    omega)
  have hgB : g.val < B := g.isLt.trans (by
    dsimp [spernerQPRowCount] at hRows
    omega)
  have hXiSelector : Spec B (State q i g)
      (SpernerQPPointCoordinateRAM.loadAt "fe.xi" "base.agent")
      (fun _ τ => State q i g τ ∧ FractionOutput (q.x.xi i) τ)
      17 := by
    intro σ ⟨hq, hagent, hgood⟩
    obtain ⟨τ, hr, hqτ, hout, hagentτ⟩ :=
      (SpernerQPPointCoordinateCasesRAM.xi_spec
        B M q "base.agent" i h1 hiB hMB hxi' (by decide))
        σ ⟨hq, hagent⟩
    exact ⟨τ, hr, ⟨hqτ, hagentτ,
      (hr.frame_var "base.good" (by decide)).trans hgood⟩,
      hout⟩
  have hSave : ∀ σ τ K,
      Run B (save saved) σ τ K →
      State q i g σ → State q i g τ := by
    intro σ τ K hr ⟨hq, hagent, hgood⟩
    exact ⟨query_frame q hq hr
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> decide)
      (by decide),
      (hr.frame_var "base.agent" (by decide)).trans hagent,
      (hr.frame_var "base.good" (by decide)).trans hgood⟩
  have hPriceSelector : Spec B
      (fun σ => State q i g σ ∧ Value saved (q.x.xi i) σ)
      (SpernerQPPointCoordinateRAM.loadAt "fe.price" "base.good")
      (fun _ τ => State q i g τ ∧
        FractionOutput (q.x.price g) τ ∧
        Value saved (q.x.xi i) τ) 17 := by
    intro σ ⟨⟨hq, hagent, hgood⟩, hsaved⟩
    obtain ⟨τ, hr, hqτ, hout, hgoodτ⟩ :=
      (SpernerQPPointCoordinateCasesRAM.price_spec
        B M q "base.good" g h1 hgB hMB hprice' (by decide))
        σ ⟨hq, hgood⟩
    exact ⟨τ, hr,
      ⟨hqτ, (hr.frame_var "base.agent" (by decide)).trans hagent,
        hgoodτ⟩,
      hout, saved_frame (q.x.xi i) hsaved hr (by
        intro suffix hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl <;> decide)⟩
  intro σ ⟨hq, hend, hrow⟩
  obtain ⟨υ, hr₁, _, _, _, hagent, hgood, _, _⟩ :=
    (SpernerQPDualRowIndexRAM.setDualRowIndices_spec
      B q.n q.m r hRows)
      σ ⟨hend, hq.2.1, hrow⟩
  have hqυ : q.Represented υ :=
    query_frame q hq hr₁
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> decide)
      (by decide)
  obtain ⟨τ, hr₂, hout⟩ :=
    (SpernerQPSlackCombineRAM.combineSlack_invariant_spec
      B M 17 17 (State q i g)
      (q.x.xi i) (q.x.price g)
      (SpernerQPPointCoordinateRAM.loadAt "fe.xi" "base.agent")
      (SpernerQPPointCoordinateRAM.loadAt "fe.price" "base.good")
      hWord hxi' hprice' hXiSelector hSave hPriceSelector)
      υ ⟨hqυ, by simpa only [i] using hagent,
        by simpa only [g] using hgood⟩
  refine ⟨τ, ?_, ?_⟩
  · have hr := hr₁.seq hr₂
    simpa only [selectDualRowValue] using hr.mono (by omega)
  · simpa only [i, g, add_comm] using hout

end FairDivision.FE.SpernerQPDualRowValueRAM
