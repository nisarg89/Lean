import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPPointCoordinateRAM
import Mathlib.Tactic

/-!
# FE potential and price coordinate loader instances

The same fixed machine command reads either array at a chosen index. These
instances make the exact query representation and rational-height premises
available to the dual and bound-row slack branches.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPointCoordinateCasesRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.FE

theorem xi_spec (B M : ℕ) (q : SpernerQPPaddedKKTQuery)
    (index : String) (i : Fin q.n)
    (hB : 1 < B) (hiB : i.val < B) (hMB : M < B)
    (hxi : Height (q.x.xi i) M)
    (hindex : index ∉
      (SpernerQPPointCoordinateRAM.loadAt "fe.xi" index).wvars) :
    Spec B
      (fun σ => q.Represented σ ∧ σ.vars index = i.val)
      (SpernerQPPointCoordinateRAM.loadAt "fe.xi" index)
      (fun _ τ => q.Represented τ ∧
        FractionOutput (q.x.xi i) τ ∧
        τ.vars index = i.val) 17 := by
  have hrep : ∀ σ, q.Represented σ →
      Represents "fe.xi" (List.ofFn q.x.xi) σ := by
    intro σ hq
    rcases hq with ⟨_, _, _, _, _, _, _, _, _, hxiRep, _, _⟩
    exact hxiRep
  simpa using SpernerQPPointCoordinateRAM.loadAt_spec
    B M q "fe.xi" index (List.ofFn q.x.xi)
    ⟨i.val, by simpa using i.isLt⟩
    hB hiB hMB hrep (by simpa using hxi) hindex

theorem price_spec (B M : ℕ) (q : SpernerQPPaddedKKTQuery)
    (index : String) (g : Fin q.m)
    (hB : 1 < B) (hgB : g.val < B) (hMB : M < B)
    (hp : Height (q.x.price g) M)
    (hindex : index ∉
      (SpernerQPPointCoordinateRAM.loadAt "fe.price" index).wvars) :
    Spec B
      (fun σ => q.Represented σ ∧ σ.vars index = g.val)
      (SpernerQPPointCoordinateRAM.loadAt "fe.price" index)
      (fun _ τ => q.Represented τ ∧
        FractionOutput (q.x.price g) τ ∧
        τ.vars index = g.val) 17 := by
  have hrep : ∀ σ, q.Represented σ →
      Represents "fe.price" (List.ofFn q.x.price) σ := by
    intro σ hq
    rcases hq with ⟨_, _, _, _, _, _, _, _, _, _, hpriceRep, _⟩
    exact hpriceRep
  simpa using SpernerQPPointCoordinateRAM.loadAt_spec
    B M q "fe.price" index (List.ofFn q.x.price)
    ⟨g.val, by simpa using g.isLt⟩
    hB hgB hMB hrep (by simpa using hp) hindex

end FairDivision.FE.SpernerQPPointCoordinateCasesRAM
