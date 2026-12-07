import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPPointCoordinateRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Dual.SpernerQPPositiveResultRAM
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Costed canonical positive-part coordinate from an FE query

The approximate point's auxiliary `u` array is not used. This command
loads ξ at the already classified local row index, then replaces a
negative result with zero. Its exact result is `max(ξᵢ,0)`.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPositiveCoordinateRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.FE

def loadPositiveXi : Com :=
  .seq (SpernerQPPointCoordinateRAM.loadAt "fe.xi" "base.local")
    SpernerQPPositiveResultRAM.positiveResult

theorem loadPositiveXi_spec (B M : ℕ)
    (q : SpernerQPPaddedKKTQuery) (i : Fin q.n)
    (hB : 1 < B) (hMB : M < B)
    (hiB : i.val < B)
    (hxi : Height (q.x.xi i) M) :
    Spec B
      (fun σ => q.Represented σ ∧
        σ.vars "base.local" = i.val)
      loadPositiveXi
      (fun _ τ => q.Represented τ ∧
        τ.vars "base.local" = i.val ∧
        FractionOutput (max (q.x.xi i) 0) τ)
      33 := by
  have hrep : ∀ σ, q.Represented σ →
      Represents "fe.xi" (List.ofFn q.x.xi) σ := by
    intro σ hq
    rcases hq with ⟨_, _, _, _, _, _, _, _, _, hxiRep, _, _⟩
    exact hxiRep
  intro σ hσ
  obtain ⟨τ₁, hr₁, hq₁, hxi₁, hlocal₁⟩ :=
    (SpernerQPPointCoordinateRAM.loadAt_spec
      B M q "fe.xi" "base.local" (List.ofFn q.x.xi)
      ⟨i.val, by simpa using i.isLt⟩ hB hiB hMB hrep
      (by simpa using hxi) (by decide)) σ hσ
  obtain ⟨τ₂, hr₂, hpositive₂⟩ :=
    (SpernerQPPositiveResultRAM.positiveResult_spec
      B (q.x.xi i) hB (hxi.1.trans_lt hMB))
      τ₁ (by simpa using hxi₁)
  have hq₂ : q.Represented τ₂ :=
    q.represented_frame hq₁ hr₂
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> decide)
      (by
        intro a ha suffix hs
        change a ++ suffix ∉ ([] : List String)
        simp)
  exact ⟨τ₂, by simpa only [loadPositiveXi] using hr₁.seq hr₂,
    hq₂,
    (hr₂.frame_var "base.local" (by decide)).trans hlocal₁,
    hpositive₂⟩

end FairDivision.FE.SpernerQPPositiveCoordinateRAM
