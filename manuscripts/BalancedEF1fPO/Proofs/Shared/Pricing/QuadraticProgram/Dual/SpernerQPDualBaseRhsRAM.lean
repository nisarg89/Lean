import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Dual.SpernerQPDualRowIndexRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Dual.SpernerQPDualRhsUniformHeight
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPRhsNumeric
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Costed valuation-dependent FE base RHS branch

Only a dual row has `r < n*m`. Quotient and remainder recover its agent
and good; the existing rational arithmetic then emits the exact negative
weighted valuation. This leaf composes the row-index and rational costs.


-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace FairDivision.FE.SpernerQPDualBaseRhsRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.FE
open SpernerQPBaseRowEndpointsRAM

def selectDualBaseRhs : Com :=
  .seq SpernerQPDualRowIndexRAM.setDualRowIndices
    SpernerQPDualRhsRAM.dualRhs

theorem selectDualBaseRhs_spec (B H : ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (r : Fin (q.n * q.m))
    (hH : 1 ≤ H) (hn : q.n ≤ H)
    (hρ : Height q.rho H)
    (hw : ∀ i, Height (q.w i) H)
    (hv : ∀ i g, Height (q.v i g) H)
    (hRowB : spernerQPRowCount q.n q.m < B)
    (hWord : 2 * (4 * H ^ 5) ^ 2 + 3 < B) :
    Spec B
      (fun σ => q.Represented σ ∧ Endpoints q.n q.m σ ∧
        σ.vars "base.row" = r.val)
      selectDualBaseRhs
      (fun _ τ => q.Represented τ ∧
        FractionOutput
          (spernerQPBaseUpperRhsNumeric q.v q.rho q.M₀ q.w r.val) τ)
      (360 * (4 * H ^ 5).size + 500) := by
  have hm : 0 < q.m := by
    by_contra h
    have hz : q.m = 0 := by omega
    have hr := r.isLt
    simp [hz] at hr
  have hi : r.val / q.m < q.n := by
    apply (Nat.div_lt_iff_lt_mul hm).2
    simpa [Nat.mul_comm] using r.isLt
  have hg : r.val % q.m < q.m := Nat.mod_lt _ hm
  let i : Fin q.n := ⟨r.val / q.m, hi⟩
  let g : Fin q.m := ⟨r.val % q.m, hg⟩
  have hrank : g.val + q.m * i.val = r.val := by
    simpa [i, g] using (Nat.mod_add_div r.val q.m)
  have hval :
      spernerQPBaseUpperRhsNumeric q.v q.rho q.M₀ q.w r.val =
        -(spernerRationalWeight q.n q.rho q.w i * q.v i g) := by
    rw [← hrank]
    have hdual : g.val + q.m * i.val < q.n * q.m := by
      simpa [hrank] using r.isLt
    rw [spernerQPBaseUpperRhsNumeric, if_pos hdual,
      spernerQP_dual_row_quotient, weight_getD, valuation_getD]
    rfl
  intro σ ⟨hq, hend, hrow⟩
  have hindex := SpernerQPDualRowIndexRAM.setDualRowIndices_spec
    B q.n q.m r hRowB
  obtain ⟨τ₁, hr₁, hend₁, hm₁, hrow₁, hagent₁,
    hgood₁, _, _⟩ := hindex σ ⟨hend, hq.2.1, hrow⟩
  have hq₁ : q.Represented τ₁ :=
    q.represented_frame hq hr₁
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> decide)
      (by
        intro a ha s hs
        change a ++ s ∉ ([] : List String)
        simp)
  have hrankB : g.val + q.m * i.val < B := by
    rw [hrank]
    exact r.isLt.trans (by
      dsimp [spernerQPRowCount] at hRowB
      omega)
  obtain ⟨τ₂, hr₂, hq₂, hout₂⟩ :=
    (spernerQPDualRhs_spec_of_query_height
      B H q i g hH hn hρ (hw i) (hv i g)
      hWord hrankB)
      τ₁ ⟨hq₁, by simpa [i] using hagent₁,
        by simpa [hrank] using hrow₁⟩
  refine ⟨τ₂, ?_, hq₂, ?_⟩
  · have hr := hr₁.seq hr₂
    simpa only [selectDualBaseRhs] using hr.mono
      (K' := 360 * (4 * H ^ 5).size + 500) (by omega)
  · simpa only [hval] using hout₂

end FairDivision.FE.SpernerQPDualBaseRhsRAM
