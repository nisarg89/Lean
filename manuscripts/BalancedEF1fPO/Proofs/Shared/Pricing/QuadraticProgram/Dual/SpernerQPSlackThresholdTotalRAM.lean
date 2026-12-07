import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Dual.SpernerQPSlackZeroThresholdRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Dual.SpernerQPSlackThresholdCompareRAM
import Mathlib.Tactic

/-!
# Total exact FE slack-threshold comparator

The positive-cap branch reuses the cross-product comparator. Either
zero cap makes the pure rational threshold zero, so the zero branch
uses the canonical rational sign and numerator. The fixed command is
correct for every query accepted by the total FE word grammar.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPSlackThresholdTotalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open FairDivision.FE

def compareTotal : Com :=
  .ite (.eq (.var "fe.D") (.lit 0))
    SpernerQPSlackZeroThresholdRAM.compareZero
    (.ite (.eq (.var "fe.C") (.lit 0))
      SpernerQPSlackZeroThresholdRAM.compareZero
      SpernerQPSlackThresholdCompareRAM.compareSlack)

theorem threshold_zero_left (C : ℕ) :
    SpernerQPSlackThresholdCompareRAM.threshold 0 C = 0 := by
  simp [SpernerQPSlackThresholdCompareRAM.threshold,
    SpernerQPSlackThresholdCompareRAM.scale]

theorem threshold_zero_right (D : ℕ) :
    SpernerQPSlackThresholdCompareRAM.threshold D 0 = 0 := by
  simp [SpernerQPSlackThresholdCompareRAM.threshold,
    SpernerQPSlackThresholdCompareRAM.scale]

/-- Positive-cap word guards are conditional; no cross-product is
executed when either cap vanishes. -/
theorem compareTotal_spec (B D C : ℕ) (q : ℚ)
    (h1 : 1 < B) (hDB : D < B) (hCB : C < B)
    (hnum : q.num.natAbs < B) (hden : q.den < B)
    (hguard : 0 < D → 0 < C →
      2 * (SpernerQPSlackThresholdCompareRAM.scale D C) ^ 2 *
        (q.num.natAbs + 1) + 3 < B) :
    Spec B
      (fun σ => σ.vars "fe.D" = D ∧
        σ.vars "fe.C" = C ∧ FractionOutput q σ)
      compareTotal
      (fun _ τ => τ.vars "mask.bit" ≤ 1 ∧
        (τ.vars "mask.bit" = 1 ↔
          q ≤ SpernerQPSlackThresholdCompareRAM.threshold D C) ∧
        τ.vars "fe.D" = D ∧ τ.vars "fe.C" = C)
      80 := by
  intro σ ⟨hDσ, hCσ, hq⟩
  have heD : (Expr.var "fe.D").evalB B σ = some D := by
    rw [← hDσ]
    apply evalB_var
    rw [hDσ]
    exact hDB
  have heC : (Expr.var "fe.C").evalB B σ = some C := by
    rw [← hCσ]
    apply evalB_var
    rw [hCσ]
    exact hCB
  have he0 : (Expr.lit 0).evalB B σ = some 0 :=
    evalB_lit (by omega)
  by_cases hD : D = 0
  · obtain ⟨τ, hr, hbit, hcrit⟩ :=
      (SpernerQPSlackZeroThresholdRAM.compareZero_spec
        B q h1 hnum) σ hq
    have hcD : (Cond.eq (.var "fe.D") (.lit 0)).evalB B σ =
        some true := by simpa [hD] using evalB_condEq heD he0
    refine ⟨τ, ?_, hbit, ?_, ?_, ?_⟩
    · simpa only [compareTotal] using
        (Run.ite_true hcD hr).mono (by simp only [Cond.size, Expr.size]; omega)
    · simpa [hD, threshold_zero_left] using hcrit
    · exact (hr.frame_var "fe.D" (by decide)).trans hDσ
    · exact (hr.frame_var "fe.C" (by decide)).trans hCσ
  · have hcD : (Cond.eq (.var "fe.D") (.lit 0)).evalB B σ =
        some false := by simpa [hD] using evalB_condEq heD he0
    by_cases hC : C = 0
    · obtain ⟨τ, hr, hbit, hcrit⟩ :=
        (SpernerQPSlackZeroThresholdRAM.compareZero_spec
          B q h1 hnum) σ hq
      have hcC : (Cond.eq (.var "fe.C") (.lit 0)).evalB B σ =
          some true := by simpa [hC] using evalB_condEq heC he0
      refine ⟨τ, ?_, hbit, ?_, ?_, ?_⟩
      · simpa only [compareTotal] using
          (Run.ite_false hcD (Run.ite_true hcC hr)).mono (by simp only [Cond.size, Expr.size]; omega)
      · simpa [hC, threshold_zero_right] using hcrit
      · exact (hr.frame_var "fe.D" (by decide)).trans hDσ
      · exact (hr.frame_var "fe.C" (by decide)).trans hCσ
    · have hDp : 0 < D := by omega
      have hCp : 0 < C := by omega
      obtain ⟨τ, hr, hbit, hcrit, hDτ, hCτ⟩ :=
        (SpernerQPSlackThresholdCompareRAM.compareSlack_spec
          B D C q hDp hCp (hguard hDp hCp) hden)
          σ ⟨hDσ, hCσ, hq⟩
      have hcC : (Cond.eq (.var "fe.C") (.lit 0)).evalB B σ =
          some false := by simpa [hC] using evalB_condEq heC he0
      refine ⟨τ, ?_, hbit, hcrit, hDτ, hCτ⟩
      simpa only [compareTotal] using
        (Run.ite_false hcD (Run.ite_false hcC hr)).mono (by simp only [Cond.size, Expr.size]; omega)

end FairDivision.FE.SpernerQPSlackThresholdTotalRAM
