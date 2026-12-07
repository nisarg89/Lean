import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPLinearCoefficientRAM
import Mathlib.Tactic

/-!
# Concrete lower and upper stationarity RHS producers

The two stationarity families have opposite upper-RHS signs.  Each
copies its local coordinate index into the existing FE linear
coefficient selector; there is no dimension-sized loop.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTRhsStationarityRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open FairDivision.FE

private def setCoordinate : Com :=
  .assign "base.col" (.var "padded.local")

def selectLowerRhs : Com :=
  .seq setCoordinate
    SpernerQPLinearCoefficientRAM.selectNegativeLinearCoefficient

def selectUpperRhs : Com :=
  .seq setCoordinate
    SpernerQPLinearCoefficientRAM.selectLinearCoefficient

private theorem setCoordinate_spec (B n m : ℕ)
    (j : Fin (n + (m + n))) (hB : j.val < B) :
    Spec B
      (fun σ => σ.vars "fe.n" = n ∧ σ.vars "fe.m" = m ∧
        σ.vars "padded.local" = j.val)
      setCoordinate
      (fun _ τ => τ.vars "fe.n" = n ∧ τ.vars "fe.m" = m ∧
        τ.vars "base.col" = j.val)
      2 := by
  rintro σ ⟨hn, hm, hlocal⟩
  have heval : (Expr.var "padded.local").evalB B σ = some j.val := by
    simpa only [hlocal] using
      (evalB_var (B := B) (σ := σ) (x := "padded.local")
        (by simpa only [hlocal] using hB))
  let τ := σ.setVar "base.col" j.val
  have hr : Run B setCoordinate σ τ 2 := by
    simpa only [setCoordinate, τ, Expr.size] using Run.assign heval
  exact ⟨τ, hr, by simpa [τ, Env.setVar] using hn,
    by simpa [τ, Env.setVar] using hm,
    by simp [τ, Env.setVar]⟩

theorem selectLowerRhs_spec (B n m : ℕ)
    (j : Fin (n + (m + n)))
    (hB : 1 < B) (hnB : n < B) (hmB : m < B)
    (hjB : j.val < B) :
    Spec B
      (fun σ => σ.vars "fe.n" = n ∧ σ.vars "fe.m" = m ∧
        σ.vars "padded.local" = j.val)
      selectLowerRhs
      (fun _ τ => FractionOutput (-spernerQPLinearNumeric n m j.val) τ)
      22 := by
  intro σ hσ
  obtain ⟨υ, hr₁, hn, hm, hcol⟩ :=
    (setCoordinate_spec B n m j hjB) σ hσ
  obtain ⟨τ, hr₂, hout, _, _, _⟩ :=
    (SpernerQPLinearCoefficientRAM.selectNegativeLinearCoefficient_spec
      B n m j hB hnB hmB hjB)
      υ ⟨hn, hm, hcol⟩
  exact ⟨τ, by simpa only [selectLowerRhs] using hr₁.seq hr₂,
    hout⟩

theorem selectUpperRhs_spec (B n m : ℕ)
    (j : Fin (n + (m + n)))
    (hB : 1 < B) (hnB : n < B) (hmB : m < B)
    (hjB : j.val < B) :
    Spec B
      (fun σ => σ.vars "fe.n" = n ∧ σ.vars "fe.m" = m ∧
        σ.vars "padded.local" = j.val)
      selectUpperRhs
      (fun _ τ => FractionOutput (spernerQPLinearNumeric n m j.val) τ)
      18 := by
  intro σ hσ
  obtain ⟨υ, hr₁, hn, hm, hcol⟩ :=
    (setCoordinate_spec B n m j hjB) σ hσ
  obtain ⟨τ, hr₂, hout, _, _, _⟩ :=
    (SpernerQPLinearCoefficientRAM.selectLinearCoefficient_spec
      B n m j hB hnB hmB hjB)
      υ ⟨hn, hm, hcol⟩
  exact ⟨τ, by simpa only [selectUpperRhs] using hr₁.seq hr₂,
    hout⟩

end FairDivision.FE.SpernerQPPaddedKKTRhsStationarityRAM
