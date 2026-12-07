import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTDimensionGuardRejectRAM
import Lax808846Proofs.Tactic

/-!
# Total costed FE query dimension guard

When the first two dimensions fit in the physical payload, their product is
bounded by the square of that payload length.  The word guard below makes the
third comparison executable on every raw header.  The command either leaves
the state intact or records invalid input; it has a constant step bound.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTDimensionGuardRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

theorem checkDimensions_reject_large_product_spec (B n m r : ℕ)
    (hrB : r < B) (hnB : n < B) (hmB : m < B)
    (hn : n ≤ r) (hm : m ≤ r) (hrrB : r * r < B)
    (hrprod : r < n * m) :
    Spec B
      (fun σ => σ.vars "input.remaining" = r ∧
        σ.vars "fe.n" = n ∧ σ.vars "fe.m" = m)
      checkDimensions
      (fun σ τ => τ = σ.setVar "input.valid" 0)
      100 := by
  rintro σ ⟨hr, hσn, hσm⟩
  have hprodB : n * m < B :=
    (Nat.mul_le_mul hn hm).trans_lt hrrB
  have hreadR : (Expr.var "input.remaining").evalB B σ = some r :=
    by simpa only [hr] using
      (evalB_var (B := B) (σ := σ) (x := "input.remaining")
        (by rw [hr]; exact hrB))
  have hreadN : (Expr.var "fe.n").evalB B σ = some n :=
    by simpa only [hσn] using
      (evalB_var (B := B) (σ := σ) (x := "fe.n")
        (by rw [hσn]; exact hnB))
  have hreadM : (Expr.var "fe.m").evalB B σ = some m :=
    by simpa only [hσm] using
      (evalB_var (B := B) (σ := σ) (x := "fe.m")
        (by rw [hσm]; exact hmB))
  have hmul : (Expr.mul (.var "fe.n") (.var "fe.m")).evalB B σ =
      some (n * m) := by
    apply evalB_bin hreadN hreadM
    simpa only [Bop.apply_mul] using hprodB
  have hfirst :
      (Cond.lt (.var "input.remaining") (.var "fe.n")).evalB B σ =
        some false := by
    simpa [hr, hσn, show ¬r < n by omega] using
      evalB_condLt hreadR hreadN
  have hsecond :
      (Cond.lt (.var "input.remaining") (.var "fe.m")).evalB B σ =
        some false := by
    simpa [hr, hσm, show ¬r < m by omega] using
      evalB_condLt hreadR hreadM
  have hthird :
      (Cond.lt (.var "input.remaining")
        (.mul (.var "fe.n") (.var "fe.m"))).evalB B σ =
        some true := by
    simpa [hr, hrprod] using evalB_condLt hreadR hmul
  have hzero : Run B (.assign "input.valid" (.lit 0)) σ
      (σ.setVar "input.valid" 0) 2 :=
    Run.assign (evalB_lit (by omega))
  have hinner := Run.ite_true (d := Com.skip) hthird hzero
  have hmiddle := Run.ite_false
    (c := Com.assign "input.valid" (.lit 0)) hsecond hinner
  have hrun := Run.ite_false
    (c := Com.assign "input.valid" (.lit 0)) hfirst hmiddle
  refine ⟨σ.setVar "input.valid" 0, ?_, rfl⟩
  simpa only [checkDimensions] using
    (hrun.mono (K' := 100) (by decide))

theorem checkDimensions_total_spec (B n m r : ℕ)
    (hrB : r < B) (hnB : n < B) (hmB : m < B)
    (hrrB : r * r < B) :
    Spec B
      (fun σ => σ.vars "input.remaining" = r ∧
        σ.vars "fe.n" = n ∧ σ.vars "fe.m" = m)
      checkDimensions
      (fun σ τ =>
        τ = if n ≤ r ∧ m ≤ r ∧ n * m ≤ r
          then σ else σ.setVar "input.valid" 0)
      100 := by
  intro σ hσ
  by_cases hn : n ≤ r
  · by_cases hm : m ≤ r
    · by_cases hprod : n * m ≤ r
      · obtain ⟨τ, hrun, hout⟩ :=
          checkDimensions_valid_spec B n m r hrB hnB hmB
            hn hm hprod σ hσ
        exact ⟨τ, hrun, by simpa [hn, hm, hprod] using hout⟩
      · obtain ⟨τ, hrun, hout⟩ :=
          checkDimensions_reject_large_product_spec B n m r
            hrB hnB hmB hn hm hrrB (by omega) σ
            ⟨hσ.1, hσ.2.1, hσ.2.2⟩
        exact ⟨τ, hrun, by simpa [hn, hm, hprod] using hout⟩
    · obtain ⟨τ, hrun, hout⟩ :=
        checkDimensions_reject_large_m_spec B n m r
          hrB hnB hmB hn (by omega) σ
          ⟨hσ.1, hσ.2.1, hσ.2.2⟩
      exact ⟨τ, hrun, by simpa [hn, hm] using hout⟩
  · obtain ⟨τ, hrun, hout⟩ :=
      checkDimensions_reject_large_n_spec B n m r
        hrB hnB (by omega) σ
        ⟨hσ.1, hσ.2.1, hσ.2.2⟩
    exact ⟨τ, hrun, by simpa [hn] using hout⟩

end FairDivision.FE.SpernerQPPaddedKKTDimensionGuardRAM
