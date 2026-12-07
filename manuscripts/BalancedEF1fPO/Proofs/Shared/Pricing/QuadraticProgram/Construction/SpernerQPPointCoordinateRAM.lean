import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTQueryMemory
import Lax109476Proofs.RamArrayResult
import Lax109476Proofs.RamReadBody
import Mathlib.Tactic

/-!
# Fixed-cost canonical FE query-point coordinate loader

The same two-command loader reads an approximate potential, price, or
positive-part coordinate. Its index is chosen by the preceding row-family
selector, and it preserves the complete represented query in memory.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPointCoordinateRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.FE

def loadAt (array index : String) : Com :=
  .seq (.assign "vec.i" (.var index))
    (Lax109476Proofs.RamArrayResult.load array)

theorem loadAt_spec (B M : ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (array index : String) (xs : List ℚ)
    (i : Fin xs.length)
    (hB : 1 < B) (hiB : i.val < B) (hMB : M < B)
    (hRep : ∀ σ, q.Represented σ → Represents array xs σ)
    (hHeight : Height (xs.get i) M)
    (hIndex : index ∉ (loadAt array index).wvars) :
    Spec B
      (fun σ => q.Represented σ ∧ σ.vars index = i.val)
      (loadAt array index)
      (fun _ τ => q.Represented τ ∧
        FractionOutput (xs.get i) τ ∧
        τ.vars index = i.val)
      17 := by
  intro σ ⟨hq, hiσ⟩
  have hfirst : Run B (.assign "vec.i" (.var index))
      σ (σ.setVar "vec.i" i.val) 2 := by
    apply Run.assign
    simpa only [hiσ] using
      (evalB_var (B := B) (σ := σ) (x := index)
        (by simpa only [hiσ] using hiB))
  have hrep₁ : Represents array xs (σ.setVar "vec.i" i.val) :=
    Lax109476Proofs.RamReadBody.represents_frame
      array xs (hRep σ hq) hfirst (by
        intro suffix hs
        change array ++ suffix ∉ ([] : List String)
        simp)
  obtain ⟨τ, hr₂, hout⟩ :=
    (Lax109476Proofs.RamArrayResult.load_spec
      B array xs i.val i.isLt hB hiB
      (hHeight.1.trans_lt hMB)
      (hHeight.2.trans_lt hMB))
      (σ.setVar "vec.i" i.val) ⟨hrep₁, by simp⟩
  have hrun : Run B (loadAt array index) σ τ 17 := by
    simpa only [loadAt] using hfirst.seq hr₂
  have hquery : q.Represented τ :=
    q.represented_frame hq hrun
      (by
        intro f hf
        change f ∉ ["vec.i", "left.s", "left.n", "left.d",
          "rat.s", "rat.n", "rat.d"]
        simp only [List.mem_cons, List.mem_singleton,
          List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> decide)
      (by
        intro a ha suffix hs
        change a ++ suffix ∉ ([] : List String)
        simp)
  have hindexτ : τ.vars index = i.val :=
    (hrun.frame_var index hIndex).trans hiσ
  exact ⟨τ, hrun, hquery, hout, hindexτ⟩

end FairDivision.FE.SpernerQPPointCoordinateRAM
