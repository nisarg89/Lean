import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPBaseRowEndpointsRAM
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Fixed-cost row-major indices inside the FE dual rectangle

Once the base-row classifier selects its first interval, this command
obtains the agent by quotient and the good by remainder. Both registers
are bounded by the query dimensions and the endpoint registers are framed.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPDualRowIndexRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open FairDivision.FE.SpernerQPBaseRowEndpointsRAM
open FairDivision.FE

def setDualRowIndices : Com :=
  .seq (.assign "base.agent" (.div (.var "base.row") (.var "fe.m")))
    (.assign "base.good"
      (.sub (.var "base.row")
        (.mul (.var "base.agent") (.var "fe.m"))))

theorem setDualRowIndices_spec (B n m : ℕ)
    (r : Fin (n * m))
    (hB : spernerQPRowCount n m < B) :
    Spec B
      (fun σ => Endpoints n m σ ∧
        σ.vars "fe.m" = m ∧ σ.vars "base.row" = r.val)
      setDualRowIndices
      (fun _ τ => Endpoints n m τ ∧
        τ.vars "fe.m" = m ∧ τ.vars "base.row" = r.val ∧
        τ.vars "base.agent" = r.val / m ∧
        τ.vars "base.good" = r.val % m ∧
        r.val / m < n ∧ r.val % m < m)
      20 := by
  have hm : 0 < m := by
    by_contra h
    have : m = 0 := by omega
    subst m
    exact (Nat.not_lt_zero r.val) r.isLt
  have hrB : r.val < B := r.isLt.trans (by
    dsimp [spernerQPRowCount] at hB
    omega)
  have hmB : m < B := by
    dsimp [spernerQPRowCount] at hB
    omega
  have hdivB : r.val / m < B :=
    (Nat.div_le_self _ _).trans_lt hrB
  have hmulB : (r.val / m) * m < B :=
    (Nat.div_mul_le_self _ _).trans_lt hrB
  have hmodB : r.val - (r.val / m) * m < B :=
    (Nat.sub_le _ _).trans_lt hrB
  have hmod : r.val - (r.val / m) * m = r.val % m := by
    simpa [Nat.mul_comm] using
      (Nat.mod_eq_sub_mul_div (x := r.val) (k := m)).symm
  have hagent : r.val / m < n := by
    apply (Nat.div_lt_iff_lt_mul hm).2
    simpa [Nat.mul_comm] using r.isLt
  have hgood : r.val % m < m := Nat.mod_lt _ hm
  rintro σ ⟨hend, hσm, hrow⟩
  have hrun : ∃ τ, Run B setDualRowIndices σ τ 20 ∧
      τ.vars "base.agent" = r.val / m ∧
      τ.vars "base.good" = r.val % m := by
    run_vcg
    all_goals simp_all [setDualRowIndices, Env.setVar,
      Bop.apply_div, Bop.apply_mul, Bop.apply_sub, hmod]
  obtain ⟨τ, hr, hτagent, hτgood⟩ := hrun
  rcases hend with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  refine ⟨τ, hr, ?_,
    (hr.frame_var "fe.m" (by decide)).trans hσm,
    (hr.frame_var "base.row" (by decide)).trans hrow,
    hτagent, hτgood, hagent, hgood⟩
  exact ⟨(hr.frame_var "base.e0" (by decide)).trans h0,
    (hr.frame_var "base.e1" (by decide)).trans h1,
    (hr.frame_var "base.e2" (by decide)).trans h2,
    (hr.frame_var "base.e3" (by decide)).trans h3,
    (hr.frame_var "base.e4" (by decide)).trans h4,
    (hr.frame_var "base.e5" (by decide)).trans h5,
    (hr.frame_var "base.e6" (by decide)).trans h6,
    (hr.frame_var "base.e7" (by decide)).trans h7⟩

end FairDivision.FE.SpernerQPDualRowIndexRAM
