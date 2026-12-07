import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Dual.SpernerQPDualBaseRhsRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPBoundRhsRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPBaseRowKindBounds
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPBaseRhsByKind
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Costed eight-family FE QP base RHS selector

The dual family uses exact rational valuation arithmetic. Each other
family is the common box RHS or zero. The result is the literal Lax
upper RHS for a numbered FE primal constraint.


-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace FairDivision.FE.SpernerQPBaseRhsSelectorRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.FE
open SpernerQPBaseRowEndpointsRAM
open SpernerQPBaseRowKindRAM

def selectBaseRhs : Com :=
  .seq classifyBaseRow
    (.ite (.eq (.var "base.kind") (.lit 0))
      SpernerQPDualBaseRhsRAM.selectDualBaseRhs
      SpernerQPBoundRhsRAM.selectBoundRhs)

theorem selectBaseRhs_spec (B H : ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (r : Fin (spernerQPRowCount q.n q.m))
    (hH : 1 ≤ H) (hn : q.n ≤ H)
    (hρ : Height q.rho H)
    (hw : ∀ i, Height (q.w i) H)
    (hv : ∀ i g, Height (q.v i g) H)
    (hM₀ : Height q.M₀ H)
    (hRowB : spernerQPRowCount q.n q.m < B)
    (h7 : 7 < B)
    (hWord : 2 * (4 * H ^ 5) ^ 2 + 3 < B) :
    Spec B
      (fun σ => q.Represented σ ∧ Endpoints q.n q.m σ ∧
        σ.vars "base.row" = r.val)
      selectBaseRhs
      (fun _ τ => q.Represented τ ∧
        FractionOutput
          (spernerQPBaseUpperRhsNumeric q.v q.rho q.M₀ q.w r.val) τ)
      (360 * (4 * H ^ 5).size + 620) := by
  intro σ ⟨hq, hend, hrow⟩
  obtain ⟨τ₁, hr₁, hend₁, hrow₁, hkind₁, hlocal₁⟩ :=
    (classifyBaseRow_spec B q.n q.m r hRowB h7)
      σ ⟨hend, hrow⟩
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
  let k := baseKind q.n q.m r.val
  have hkB : k < B :=
    (baseKind_le_seven q.n q.m r.val).trans_lt h7
  have hvar : (Expr.var "base.kind").evalB B τ₁ = some k := by
    simpa only [hkind₁] using
      (evalB_var (B := B) (σ := τ₁) (x := "base.kind")
        (by rw [hkind₁]; exact hkB))
  have hzero : (Expr.lit 0).evalB B τ₁ = some 0 :=
    evalB_lit (by omega)
  by_cases hk0 : k = 0
  · have hdual : r.val < q.n * q.m :=
      (kind_zero_iff q.n q.m r.val).mp hk0
    let rd : Fin (q.n * q.m) := ⟨r.val, hdual⟩
    obtain ⟨τ₂, hr₂, hq₂, hout₂⟩ :=
      (SpernerQPDualBaseRhsRAM.selectDualBaseRhs_spec
        B H q rd hH hn hρ hw hv hRowB hWord)
        τ₁ ⟨hq₁, hend₁, hrow₁⟩
    have hc : (Cond.eq (.var "base.kind") (.lit 0)).evalB B τ₁ =
        some true := by
      simpa [hk0] using (evalB_condEq hvar hzero)
    have hrun : Run B selectBaseRhs σ τ₂ _ := hr₁.seq (Run.ite_true hc hr₂)
    refine ⟨τ₂, ?_, hq₂, ?_⟩
    · simpa only [selectBaseRhs] using
        (hrun.mono (K' := 360 * (4 * H ^ 5).size + 620)
          (by simp only [Cond.size, Expr.size]; omega))
    · simpa [rd] using hout₂
  · have hk : 1 ≤ k ∧ k ≤ 7 := by
      constructor
      · omega
      · exact baseKind_le_seven q.n q.m r.val
    have hHM : H ≤ 4 * H ^ 5 := by
      have hp : H ≤ H ^ 5 := by
        simpa only [pow_one] using
          (Nat.pow_le_pow_right hH (by decide : 1 ≤ 5))
      omega
    have hCapSq : 4 * H ^ 5 ≤ (4 * H ^ 5) ^ 2 := by
      simpa only [pow_one] using
        (Nat.pow_le_pow_right (by omega : 1 ≤ 4 * H ^ 5)
          (by decide : 1 ≤ 2))
    have hHB : H < B := by omega
    obtain ⟨τ₂, hr₂, hq₂, _, hout₂⟩ :=
      (SpernerQPBoundRhsRAM.selectBoundRhs_spec
        B H q k hk h7 hHB hM₀)
        τ₁ ⟨hq₁, hkind₁⟩
    have hvalue :
        (if k < 5 ∨ k = 6 then q.M₀ else 0) =
          spernerQPBaseUpperRhsNumeric
            q.v q.rho q.M₀ q.w r.val := by
      calc
        (if k < 5 ∨ k = 6 then q.M₀ else 0) =
            spernerQPBaseUpperRhsByKind q.v q.rho q.M₀ q.w
              (baseKind q.n q.m r.val)
              (baseLocal q.n q.m r.val) := by
                simpa only [k] using
                  (spernerQPBaseUpperRhsByKind_bound
                    q.v q.rho q.M₀ q.w k
                    (baseLocal q.n q.m r.val) hk).symm
        _ = _ := spernerQPBaseUpperRhsByKind_correct
          q.v q.rho q.M₀ q.w r.val r.isLt
    have hc : (Cond.eq (.var "base.kind") (.lit 0)).evalB B τ₁ =
        some false := by
      simpa [hk0] using (evalB_condEq hvar hzero)
    have hrun : Run B selectBaseRhs σ τ₂ _ := hr₁.seq (Run.ite_false hc hr₂)
    refine ⟨τ₂, ?_, hq₂, ?_⟩
    · simpa only [selectBaseRhs] using
        (hrun.mono (K' := 360 * (4 * H ^ 5).size + 620)
          (by simp only [Cond.size, Expr.size]; omega))
    · simpa only [hvalue] using hout₂

end FairDivision.FE.SpernerQPBaseRhsSelectorRAM
