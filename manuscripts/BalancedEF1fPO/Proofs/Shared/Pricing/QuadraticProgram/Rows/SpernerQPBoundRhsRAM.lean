import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPBaseRhsByKind
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPBoxRhsRAM
import Lax109476Proofs.RamPadSelector
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Costed constant RHS branch for the seven FE bound-row families

The row classifier has already produced a kind in `1..7`. Families
`1..4` and `6` read `M₀`; families `5` and `7` emit zero. The valuation
branch `0` is handled by the separate dual-RHS command.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPBoundRhsRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.FE

def selectBoundRhs : Com :=
  .ite (.lt (.var "base.kind") (.lit 5))
    SpernerQPBoxRhsRAM.loadBoxRhs
    (.ite (.eq (.var "base.kind") (.lit 6))
      SpernerQPBoxRhsRAM.loadBoxRhs
      (Lax109476Proofs.RamPadSelector.constantFraction 0))

/-- Every nondual family has the same cost bound. -/
theorem selectBoundRhs_spec (B M : ℕ)
    (q : SpernerQPPaddedKKTQuery) (k : ℕ)
    (hk : 1 ≤ k ∧ k ≤ 7)
    (hB : 7 < B) (hMB : M < B)
    (hM₀ : Height q.M₀ M) :
    Spec B
      (fun σ => q.Represented σ ∧ σ.vars "base.kind" = k)
      selectBoundRhs
      (fun _ τ => q.Represented τ ∧
        τ.vars "base.kind" = k ∧
        FractionOutput (if k < 5 ∨ k = 6 then q.M₀ else 0) τ)
      40 := by
  intro σ ⟨hq, hkind⟩
  have h1 : 1 < B := by omega
  have hkB : k < B := hk.2.trans_lt hB
  have hvar : (Expr.var "base.kind").evalB B σ = some k := by
    simpa only [hkind] using
      (evalB_var (B := B) (σ := σ) (x := "base.kind")
        (by rw [hkind]; exact hkB))
  have h5 : (Expr.lit 5).evalB B σ = some 5 :=
    evalB_lit (by omega)
  have h6 : (Expr.lit 6).evalB B σ = some 6 :=
    evalB_lit (by omega)
  by_cases hsmall : k < 5
  · obtain ⟨τ, hr, hqτ, hout⟩ :=
      (SpernerQPBoxRhsRAM.loadBoxRhs_spec
        B M q h1 hMB hM₀) σ hq
    have hc : (Cond.lt (.var "base.kind") (.lit 5)).evalB B σ =
        some true := by
      simpa [hsmall] using (evalB_condLt hvar h5)
    have hrun := Run.ite_true
      (d := .ite (.eq (.var "base.kind") (.lit 6))
        SpernerQPBoxRhsRAM.loadBoxRhs
        (Lax109476Proofs.RamPadSelector.constantFraction 0)) hc hr
    refine ⟨τ, ?_, hqτ, ?_, ?_⟩
    · simpa only [selectBoundRhs] using (hrun.mono (K' := 40) (by decide))
    · exact (hrun.frame_var "base.kind" (by decide)).trans hkind
    · simpa [hsmall] using hout
  · have hc : (Cond.lt (.var "base.kind") (.lit 5)).evalB B σ =
        some false := by
      simpa [hsmall] using (evalB_condLt hvar h5)
    by_cases h6eq : k = 6
    · obtain ⟨τ, hr, hqτ, hout⟩ :=
        (SpernerQPBoxRhsRAM.loadBoxRhs_spec
          B M q h1 hMB hM₀) σ hq
      have hc6 : (Cond.eq (.var "base.kind") (.lit 6)).evalB B σ =
          some true := by
        simpa [h6eq] using (evalB_condEq hvar h6)
      have hinner := Run.ite_true
        (d := Lax109476Proofs.RamPadSelector.constantFraction 0) hc6 hr
      have hrun := Run.ite_false
        (c := SpernerQPBoxRhsRAM.loadBoxRhs) hc hinner
      refine ⟨τ, ?_, hqτ, ?_, ?_⟩
      · simpa only [selectBoundRhs] using (hrun.mono (K' := 40) (by decide))
      · exact (hrun.frame_var "base.kind" (by decide)).trans hkind
      · simpa [hsmall, h6eq] using hout
    · obtain ⟨τ, hr, hout⟩ :=
        (Lax109476Proofs.RamPadSelector.constantFraction_spec
          B 0 h1 (by omega)) σ True.intro
      have hqτ : q.Represented τ :=
        q.represented_frame hq hr
          (by
            intro f hf
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
            rcases hf with rfl | rfl | rfl | rfl <;> decide)
          (by
            intro a ha s hs
            change a ++ s ∉ ([] : List String)
            simp)
      have hc6 : (Cond.eq (.var "base.kind") (.lit 6)).evalB B σ =
          some false := by
        simpa [h6eq] using (evalB_condEq hvar h6)
      have hinner := Run.ite_false
        (c := SpernerQPBoxRhsRAM.loadBoxRhs) hc6 hr
      have hrun := Run.ite_false
        (c := SpernerQPBoxRhsRAM.loadBoxRhs) hc hinner
      refine ⟨τ, ?_, hqτ, ?_, ?_⟩
      · simpa only [selectBoundRhs] using (hrun.mono (K' := 40) (by decide))
      · exact (hrun.frame_var "base.kind" (by decide)).trans hkind
      · simpa [hsmall, h6eq] using hout

end FairDivision.FE.SpernerQPBoundRhsRAM
