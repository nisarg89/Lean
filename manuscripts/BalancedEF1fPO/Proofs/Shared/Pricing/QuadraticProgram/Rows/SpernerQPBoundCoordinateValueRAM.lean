import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPPointCoordinateCasesRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Dual.SpernerQPPositiveCoordinateRAM
import Lax109476Proofs.RamResultNegation
import Mathlib.Tactic

/-!
# Signed coordinate values for the six simple FE bound-row families

Positive ξ and price values use the existing array loader.  Positive
`u` values are computed as `max(ξ,0)` from the ξ array, independently
of the query's auxiliary positive-part array.  Negative variants use
the fixed four-step rational sign flip.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPBoundCoordinateValueRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.FE

def negativeXi : Com :=
  .seq (SpernerQPPointCoordinateRAM.loadAt "fe.xi" "base.local")
    Lax109476Proofs.RamResultNegation.negateResult

def negativePrice : Com :=
  .seq (SpernerQPPointCoordinateRAM.loadAt "fe.price" "base.local")
    Lax109476Proofs.RamResultNegation.negateResult

def negativePositiveXi : Com :=
  .seq SpernerQPPositiveCoordinateRAM.loadPositiveXi
    Lax109476Proofs.RamResultNegation.negateResult

private theorem query_frame {B K : ℕ} {c : Com}
    {σ τ : Env} (q : SpernerQPPaddedKKTQuery)
    (h : q.Represented σ) (hr : Run B c σ τ K)
    (hf : ∀ f ∈ ["fe.n", "fe.m", "fe.D", "fe.C"],
      f ∉ c.wvars) (ha : c.warrs = []) : q.Represented τ :=
  q.represented_frame h hr hf (by
    intro a ha' suffix hs
    rw [ha]
    simp)

theorem negativeXi_spec (B M : ℕ)
    (q : SpernerQPPaddedKKTQuery) (i : Fin q.n)
    (hB : 1 < B) (hMB : M < B) (hiB : i.val < B)
    (hxi : Height (q.x.xi i) M) :
    Spec B
      (fun σ => q.Represented σ ∧ σ.vars "base.local" = i.val)
      negativeXi
      (fun _ τ => q.Represented τ ∧
        τ.vars "base.local" = i.val ∧
        FractionOutput (-(q.x.xi i)) τ)
      21 := by
  intro σ hσ
  obtain ⟨υ, hr₁, hqυ, hout, hlocalυ⟩ :=
    (SpernerQPPointCoordinateCasesRAM.xi_spec
      B M q "base.local" i hB hiB hMB hxi (by decide)) σ hσ
  obtain ⟨τ, hr₂, hneg⟩ :=
    (Lax109476Proofs.RamResultNegation.negateResult_spec
      B (q.x.xi i) hB) υ hout
  refine ⟨τ, ?_, ?_, ?_, hneg⟩
  · simpa only [negativeXi] using hr₁.seq hr₂
  · exact query_frame q hqυ hr₂
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> decide)
      (by decide)
  · exact (hr₂.frame_var "base.local" (by decide)).trans hlocalυ

theorem negativePrice_spec (B M : ℕ)
    (q : SpernerQPPaddedKKTQuery) (g : Fin q.m)
    (hB : 1 < B) (hMB : M < B) (hgB : g.val < B)
    (hprice : Height (q.x.price g) M) :
    Spec B
      (fun σ => q.Represented σ ∧ σ.vars "base.local" = g.val)
      negativePrice
      (fun _ τ => q.Represented τ ∧
        τ.vars "base.local" = g.val ∧
        FractionOutput (-(q.x.price g)) τ)
      21 := by
  intro σ hσ
  obtain ⟨υ, hr₁, hqυ, hout, hlocalυ⟩ :=
    (SpernerQPPointCoordinateCasesRAM.price_spec
      B M q "base.local" g hB hgB hMB hprice (by decide)) σ hσ
  obtain ⟨τ, hr₂, hneg⟩ :=
    (Lax109476Proofs.RamResultNegation.negateResult_spec
      B (q.x.price g) hB) υ hout
  refine ⟨τ, ?_, ?_, ?_, hneg⟩
  · simpa only [negativePrice] using hr₁.seq hr₂
  · exact query_frame q hqυ hr₂
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> decide)
      (by decide)
  · exact (hr₂.frame_var "base.local" (by decide)).trans hlocalυ

theorem negativePositiveXi_spec (B M : ℕ)
    (q : SpernerQPPaddedKKTQuery) (i : Fin q.n)
    (hB : 1 < B) (hMB : M < B) (hiB : i.val < B)
    (hxi : Height (q.x.xi i) M) :
    Spec B
      (fun σ => q.Represented σ ∧ σ.vars "base.local" = i.val)
      negativePositiveXi
      (fun _ τ => q.Represented τ ∧
        τ.vars "base.local" = i.val ∧
        FractionOutput (-(max (q.x.xi i) 0)) τ)
      37 := by
  intro σ hσ
  obtain ⟨υ, hr₁, hqυ, hlocalυ, hout⟩ :=
    (SpernerQPPositiveCoordinateRAM.loadPositiveXi_spec
      B M q i hB hMB hiB hxi) σ hσ
  obtain ⟨τ, hr₂, hneg⟩ :=
    (Lax109476Proofs.RamResultNegation.negateResult_spec
      B (max (q.x.xi i) 0) hB) υ hout
  refine ⟨τ, ?_, ?_, ?_, hneg⟩
  · simpa only [negativePositiveXi] using hr₁.seq hr₂
  · exact query_frame q hqυ hr₂
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> decide)
      (by decide)
  · exact (hr₂.frame_var "base.local" (by decide)).trans hlocalυ

end FairDivision.FE.SpernerQPBoundCoordinateValueRAM
