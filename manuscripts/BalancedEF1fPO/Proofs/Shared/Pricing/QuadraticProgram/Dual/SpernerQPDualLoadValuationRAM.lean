import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTQueryMemory
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPRowNumericLayout
import Lax109476Proofs.RamReadBody
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Costed row-major valuation load for one FE dual inequality

The first `n*m` base rows are indexed by `g + m*i`. This command sets the
rational-array index to that same rank and loads the normalized valuation
`v_ig` into the right fraction registers. It does not change the query.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPDualLoadValuationRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamFractionInterface
open Lax109476Proofs.RationalArithmeticBounds
open Lax109476Proofs.RamMatrixStorage
open FairDivision.FE

def loadDualValuation : Com :=
  .seq (.assign "vec.i" (.var "base.row"))
    (loadRight "fe.v")

theorem loadDualValuation_spec (B M : ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (i : Fin q.n) (g : Fin q.m)
    (h1 : 1 < B) (hMB : M < B)
    (hrankB : g.val + q.m * i.val < B)
    (hv : Height (q.v i g) M) :
    Spec B
      (fun σ => q.Represented σ ∧
        σ.vars "base.row" = g.val + q.m * i.val)
      loadDualValuation
      (fun _ τ => q.Represented τ ∧
        RightValue (q.v i g) τ ∧
        τ.vars "base.row" = g.val + q.m * i.val)
      11 := by
  let rank := g.val + q.m * i.val
  have hrank : rank < (flatten q.v).length := by
    have hRank : rank < q.n * q.m := by
      simpa only [rank, Nat.add_comm, Nat.mul_comm] using
        (Lax109476Proofs.RamMatrixStorage.row_index_lt i g)
    exact hRank.trans_eq
      (Lax109476Proofs.RamMatrixStorage.flatten_length
        (m := q.n) (n := q.m) q.v).symm
  have hentry : (flatten q.v)[rank] = q.v i g := by
    simpa [rank, Nat.add_comm, Nat.mul_comm] using
      (Lax109476Proofs.RamMatrixStorage.flatten_entry q.v i g)
  intro σ ⟨hq, hrow⟩
  have hrep : Represents "fe.v" (flatten q.v) σ := hq.2.2.2.2.1
  have hfirst : ∃ τ, Run B
      (.assign "vec.i" (.var "base.row")) σ τ 2 ∧
      τ.vars "vec.i" = rank := by
    run_vcg
    all_goals simp_all [Env.setVar, rank]
  obtain ⟨τ₁, hr₁, hi₁⟩ := hfirst
  have hrep₁ : Represents "fe.v" (flatten q.v) τ₁ :=
    Lax109476Proofs.RamReadBody.represents_frame
      "fe.v" (flatten q.v) hrep hr₁ (by
        intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl <;> decide)
  obtain ⟨τ₂, hr₂, hrightOut⟩ :=
    (loadRight_spec B "fe.v" (flatten q.v) rank
      hrank h1 hrankB
      (by simpa [hentry] using hv.1.trans_lt hMB)
      (by simpa [hentry] using hv.2.trans_lt hMB))
      τ₁ ⟨hrep₁, hi₁⟩
  have hright₂ : RightValue (q.v i g) τ₂ :=
    rightValue_of_output (q.v i g) τ₂ (by
      simpa only [hentry] using hrightOut)
  have hquery₂ : q.Represented τ₂ := by
    apply q.represented_frame
      (σ := σ) (τ := τ₂) (B := B) (K := 11)
      hq (by simpa only [loadDualValuation] using hr₁.seq hr₂)
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> decide
    · intro a ha s hs
      change a ++ s ∉ ([] : List String)
      simp
  refine ⟨τ₂, ?_, hquery₂, hright₂, ?_⟩
  · simpa only [loadDualValuation] using hr₁.seq hr₂
  · exact (hr₂.frame_var "base.row" (by decide)).trans
      ((hr₁.frame_var "base.row" (by decide)).trans hrow)

end FairDivision.FE.SpernerQPDualLoadValuationRAM
