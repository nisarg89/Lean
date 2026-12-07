import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTQueryMemory
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Dual.SpernerQPWeightSlopeRAM
import Lax109476Proofs.RamReadBody
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Costed load of one FE welfare weight coordinate

The dual-row index command has put the agent number in `base.agent`.
This fixed command reads the normalized query weight `w_i` into the right
fraction registers and restores `vec.i=0` for the singleton intercept read.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPDualLoadWeightRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamFractionInterface
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.FE

def loadWeightAndReset : Com :=
  .seq (.assign "vec.i" (.var "base.agent"))
    (.seq (loadRight "fe.w")
      (.assign "vec.i" (.lit 0)))

theorem loadWeightAndReset_spec (B M : ℕ)
    (q : SpernerQPPaddedKKTQuery) (i : Fin q.n)
    (h1 : 1 < B) (hMB : M < B)
    (hiB : i.val < B)
    (hw : Height (q.w i) M) :
    Spec B
      (fun σ => q.Represented σ ∧
        σ.vars "base.agent" = i.val)
      loadWeightAndReset
      (fun _ τ => q.Represented τ ∧
        RightValue (q.w i) τ ∧
        τ.vars "base.agent" = i.val ∧ τ.vars "vec.i" = 0)
      13 := by
  intro σ ⟨hq, hagent⟩
  rcases hq with ⟨hn, hm, hD, hC, hv, hρ, hM₀,
    hlam, hweights, hxi, hprice, hpositive⟩
  have hfirst : ∃ τ, Run B
      (.assign "vec.i" (.var "base.agent")) σ τ 2 ∧
      τ.vars "vec.i" = i.val := by
    run_vcg
    all_goals simp_all [Env.setVar]
  obtain ⟨τ₁, hr₁, hi₁⟩ := hfirst
  have hw₁ : Represents "fe.w" (List.ofFn q.w) τ₁ :=
    Lax109476Proofs.RamReadBody.represents_frame
      "fe.w" (List.ofFn q.w) hweights hr₁ (by
        intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl <;> decide)
  obtain ⟨τ₂, hr₂, hrightOut⟩ :=
    (loadRight_spec B "fe.w" (List.ofFn q.w) i.val
      (by simpa using i.isLt) h1 hiB
      (by simpa using hw.1.trans_lt hMB)
      (by simpa using hw.2.trans_lt hMB))
      τ₁ ⟨hw₁, hi₁⟩
  have hright₂ : RightValue (q.w i) τ₂ :=
    rightValue_of_output (q.w i) τ₂ (by simpa using hrightOut)
  have hlast : ∃ τ, Run B (.assign "vec.i" (.lit 0)) τ₂ τ 2 ∧
      τ.vars "vec.i" = 0 := by
    run_vcg
    all_goals simp [Env.setVar]
  obtain ⟨τ₃, hr₃, hi₃⟩ := hlast
  have hright₃ : RightValue (q.w i) τ₃ :=
    SpernerQPWeightSlopeRAM.right_frame hr₃ hright₂
      (by decide) (by decide) (by decide)
  have hquery₃ : q.Represented τ₃ := by
    apply q.represented_frame
      (σ := σ) (τ := τ₃) (B := B) (K := 13)
      ⟨hn, hm, hD, hC, hv, hρ, hM₀,
        hlam, hweights, hxi, hprice, hpositive⟩
      (by simpa only [loadWeightAndReset] using
        (hr₁.seq (hr₂.seq hr₃)))
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> decide
    · intro a ha s hs
      change a ++ s ∉ ([] : List String)
      simp
  refine ⟨τ₃, ?_, hquery₃, hright₃, ?_, hi₃⟩
  · simpa only [loadWeightAndReset] using hr₁.seq (hr₂.seq hr₃)
  · exact (hr₃.frame_var "base.agent" (by decide)).trans
      ((hr₂.frame_var "base.agent" (by decide)).trans
        ((hr₁.frame_var "base.agent" (by decide)).trans hagent))

end FairDivision.FE.SpernerQPDualLoadWeightRAM
