import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPQuadraticSelectorRAM
import Lax109476Proofs.RamResultNegation
import Lax109476Proofs.RamPadSelector
import Mathlib.Tactic

/-!
# Exact stationarity diagonal matrix entries

A primal-coordinate column contributes `±Q_j` only when its numeric
column equals the stationarity row's local coordinate.  The lower row
uses a sign flip; the upper row uses the direct diagonal coefficient.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTStationarityDiagonalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.FE

private def zero : Com :=
  Lax109476Proofs.RamPadSelector.constantFraction 0

private def setColumn : Com :=
  .assign "base.col" (.var "base.unsplitCol")

def upperDiagonal : Com :=
  .ite (.eq (.var "padded.local") (.var "base.unsplitCol"))
    (.seq setColumn SpernerQPQuadraticSelectorRAM.selectQuadratic)
    zero

def lowerDiagonal : Com :=
  .ite (.eq (.var "padded.local") (.var "base.unsplitCol"))
    (.seq setColumn
      (.seq SpernerQPQuadraticSelectorRAM.selectQuadratic
        Lax109476Proofs.RamResultNegation.negateResult))
    zero

private theorem setColumn_spec (B : ℕ)
    (q : SpernerQPPaddedKKTQuery) (c : ℕ) (hcB : c < B) :
    Spec B
      (fun σ => q.Represented σ ∧
        σ.vars "base.unsplitCol" = c)
      setColumn
      (fun _ τ => q.Represented τ ∧
        τ.vars "base.col" = c)
      2 := by
  intro σ ⟨hq, hcol⟩
  have heval : (Expr.var "base.unsplitCol").evalB B σ = some c := by
    simpa only [hcol] using
      (evalB_var (B := B) (σ := σ) (x := "base.unsplitCol")
        (by rw [hcol]; exact hcB))
  let τ := σ.setVar "base.col" c
  have hr : Run B setColumn σ τ 2 := by
    simpa only [setColumn, τ, Expr.size] using Run.assign heval
  exact ⟨τ, hr,
    q.represented_frame hq hr
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> decide)
      (by
        intro a ha suffix hs
        change a ++ suffix ∉ ([] : List String)
        simp),
    by simp [τ, Env.setVar]⟩

private theorem conditions (B a c : ℕ)
    (σ : Env) (hB : 1 < B) (haB : a < B) (hcB : c < B)
    (ha : σ.vars "padded.local" = a)
    (hc : σ.vars "base.unsplitCol" = c) :
    (Cond.eq (.var "padded.local") (.var "base.unsplitCol")).evalB
      B σ = some (a == c) := by
  have hea : (Expr.var "padded.local").evalB B σ = some a := by
    simpa only [ha] using
      (evalB_var (B := B) (σ := σ) (x := "padded.local")
        (by rw [ha]; exact haB))
  have hec : (Expr.var "base.unsplitCol").evalB B σ = some c := by
    simpa only [hc] using
      (evalB_var (B := B) (σ := σ) (x := "base.unsplitCol")
        (by rw [hc]; exact hcB))
  simpa using evalB_condEq hea hec

theorem upperDiagonal_spec (B M : ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (a c : Fin (q.n + (q.m + q.n)))
    (hWord : 2 * M ^ 2 + 3 < B)
    (hDimB : q.n + q.m < B)
    (haB : a.val < B) (hcB : c.val < B)
    (hlam : Height q.lam M) :
    Spec B
      (fun σ => q.Represented σ ∧
        σ.vars "padded.local" = a.val ∧
        σ.vars "base.unsplitCol" = c.val)
      upperDiagonal
      (fun _ τ => FractionOutput
        (if a.val = c.val then q.quadraticNumeric c.val else 0) τ)
      (72 * M.size + 133) := by
  intro σ ⟨hq, ha, hc⟩
  have h1 : 1 < B := by nlinarith
  have hcond := conditions B a.val c.val σ h1 haB hcB ha hc
  by_cases heq : a.val = c.val
  · obtain ⟨υ, hr₁, hqυ, hcolυ⟩ :=
      (setColumn_spec B q c.val hcB) σ ⟨hq, hc⟩
    obtain ⟨τ, hr₂, _, hout⟩ :=
      (SpernerQPQuadraticSelectorRAM.selectQuadratic_spec
        B M q c hWord hDimB hcB hlam)
        υ ⟨hqυ, hcolυ⟩
    refine ⟨τ, ?_, ?_⟩
    · have hr := Run.ite_true
        (b := .eq (.var "padded.local") (.var "base.unsplitCol"))
        (d := zero) (by simpa [heq] using hcond)
        (hr₁.seq hr₂)
      simpa only [upperDiagonal] using hr.mono
        (K' := 72 * M.size + 133)
        (by simp only [Cond.size, Expr.size]; omega)
    · simpa [heq] using hout
  · obtain ⟨τ, hr, hout⟩ :=
      (Lax109476Proofs.RamPadSelector.constantFraction_spec
        B 0 h1 (by omega)) σ True.intro
    refine ⟨τ, ?_, ?_⟩
    · have hrun := Run.ite_false
        (b := .eq (.var "padded.local") (.var "base.unsplitCol"))
        (c := .seq setColumn SpernerQPQuadraticSelectorRAM.selectQuadratic)
        (by simpa [heq] using hcond) hr
      simpa only [upperDiagonal, zero] using
        hrun.mono (K' := 72 * M.size + 133)
          (by simp only [Cond.size, Expr.size]; omega)
    · simpa [heq] using hout

theorem lowerDiagonal_spec (B M : ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (a c : Fin (q.n + (q.m + q.n)))
    (hWord : 2 * M ^ 2 + 3 < B)
    (hDimB : q.n + q.m < B)
    (haB : a.val < B) (hcB : c.val < B)
    (hlam : Height q.lam M) :
    Spec B
      (fun σ => q.Represented σ ∧
        σ.vars "padded.local" = a.val ∧
        σ.vars "base.unsplitCol" = c.val)
      lowerDiagonal
      (fun _ τ => FractionOutput
        (if a.val = c.val then -q.quadraticNumeric c.val else 0) τ)
      (72 * M.size + 137) := by
  intro σ ⟨hq, ha, hc⟩
  have h1 : 1 < B := by nlinarith
  have hcond := conditions B a.val c.val σ h1 haB hcB ha hc
  by_cases heq : a.val = c.val
  · obtain ⟨υ, hr₁, hqυ, hcolυ⟩ :=
      (setColumn_spec B q c.val hcB) σ ⟨hq, hc⟩
    obtain ⟨τ₁, hr₂, _, hout₁⟩ :=
      (SpernerQPQuadraticSelectorRAM.selectQuadratic_spec
        B M q c hWord hDimB hcB hlam)
        υ ⟨hqυ, hcolυ⟩
    obtain ⟨τ, hr₃, hout⟩ :=
      (Lax109476Proofs.RamResultNegation.negateResult_spec
        B (q.quadraticNumeric c.val) h1) τ₁ hout₁
    refine ⟨τ, ?_, ?_⟩
    · have hr := Run.ite_true
        (b := .eq (.var "padded.local") (.var "base.unsplitCol"))
        (d := zero) (by simpa [heq] using hcond)
        (hr₁.seq (hr₂.seq hr₃))
      simpa only [lowerDiagonal] using hr.mono
        (K' := 72 * M.size + 137)
        (by simp only [Cond.size, Expr.size]; omega)
    · simpa [heq] using hout
  · obtain ⟨τ, hr, hout⟩ :=
      (Lax109476Proofs.RamPadSelector.constantFraction_spec
        B 0 h1 (by omega)) σ True.intro
    refine ⟨τ, ?_, ?_⟩
    · have hrun := Run.ite_false
        (b := .eq (.var "padded.local") (.var "base.unsplitCol"))
        (c := .seq setColumn
          (.seq SpernerQPQuadraticSelectorRAM.selectQuadratic
            Lax109476Proofs.RamResultNegation.negateResult))
        (by simpa [heq] using hcond) hr
      simpa only [lowerDiagonal, zero] using
        hrun.mono (K' := 72 * M.size + 137)
          (by simp only [Cond.size, Expr.size]; omega)
    · simpa [heq] using hout

end FairDivision.FE.SpernerQPPaddedKKTStationarityDiagonalRAM
