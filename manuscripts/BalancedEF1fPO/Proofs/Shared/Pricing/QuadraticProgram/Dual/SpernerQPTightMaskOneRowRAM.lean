import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Dual.SpernerQPTightMaskBuildRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Dual.SpernerQPSlackThresholdCompareRAM
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# One exact FE active-mask bit from a costed rational slack producer

The final comparison is the fixed integer cross-product program. The
remaining row-specific arithmetic obligation is a uniform IMP+ command
that emits the canonical rational slack for the current literal QP row.
The indexed bit produced here is exactly the Boolean mask word later
consumed by the padded KKT LP.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPTightMaskOneRowRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open FairDivision.FE

/-- Literal row slack at the canonicalized approximate QP point. -/
def slack (q : SpernerQPPaddedKKTQuery)
    (i : Fin (spernerQPRowCount q.n q.m)) : ℚ :=
  let row := (spernerQPRowFinEquiv q.n q.m).symm i
  spernerQPRowValue row (spernerQPPositivePart q.x) -
    (spernerQPRhs q.v q.rho q.M₀ row).eval q.w

theorem detected_eq_decide (q : SpernerQPPaddedKKTQuery)
    (i : Fin (spernerQPRowCount q.n q.m)) :
    spernerQPDetectedTightMask q.v q.rho q.M₀ q.w
      q.x q.D q.C i =
        decide (slack q i ≤
          SpernerQPSlackThresholdCompareRAM.threshold q.D q.C) := by
  rfl

/-- The row-specific part is the rational slack producer. -/
def selectMaskBit (slackSelector : Com) : Com :=
  .seq slackSelector
    SpernerQPSlackThresholdCompareRAM.compareSlack

theorem selectMaskBit_spec (B slackCost : ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (slackSelector : Com)
    (hD : 0 < q.D) (hC : 0 < q.C)
    (hguard : ∀ i : Fin (spernerQPRowCount q.n q.m),
      2 * (SpernerQPSlackThresholdCompareRAM.scale q.D q.C) ^ 2 *
        ((slack q i).num.natAbs + 1) + 3 < B)
    (hden : ∀ i : Fin (spernerQPRowCount q.n q.m),
      (slack q i).den < B)
    (hslack : ∀ i : Fin (spernerQPRowCount q.n q.m),
      Spec B
        (fun σ => SpernerQPTightMaskBuildRAM.MaskBuildInvariant q σ ∧
          σ.vars "mask.i" = i.val)
        slackSelector
        (fun _ τ => SpernerQPTightMaskBuildRAM.MaskBuildInvariant q τ ∧
          τ.vars "mask.i" = i.val ∧
          FractionOutput (slack q i) τ)
        slackCost) :
    ∀ i : Fin (spernerQPRowCount q.n q.m),
    Spec B
      (fun σ => SpernerQPTightMaskBuildRAM.MaskBuildInvariant q σ ∧
        σ.vars "mask.i" = i.val)
      (selectMaskBit slackSelector)
      (fun _ τ => SpernerQPTightMaskBuildRAM.MaskBuildInvariant q τ ∧
        τ.vars "mask.i" = i.val ∧
        τ.vars "mask.bit" =
          SpernerQPTightMaskBuildRAM.maskBit q i.val)
      (slackCost + 60) := by
  intro i σ hσ
  obtain ⟨υ, hr₁, hIυ, hiυ, hslackυ⟩ :=
    hslack i σ hσ
  obtain ⟨τ, hr₂, hbitBound, hbitCriterion, hDτ, hCτ⟩ :=
    (SpernerQPSlackThresholdCompareRAM.compareSlack_spec
      B q.D q.C (slack q i) hD hC (hguard i) (hden i))
      υ ⟨hIυ.1.2.2.1, hIυ.1.2.2.2.1, hslackυ⟩
  have hqτ : q.Represented τ :=
    q.represented_frame hIυ.1 hr₂
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> decide)
      (by
        intro a ha suffix hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hs
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hs with rfl | rfl | rfl <;> decide)
  have hbelowτ :
      Lax808846Proofs.Reasoning.Lib.Fill.Below "fe.mask" "mask.i"
        (spernerQPRowCount q.n q.m)
        (SpernerQPTightMaskBuildRAM.maskBit q) τ :=
    hIυ.2.1.of_eq
      (hr₂.frame_arr "fe.mask" (by decide))
      (hr₂.frame_var "mask.i" (by decide))
  have hcountτ : τ.vars "mask.count" =
      spernerQPRowCount q.n q.m :=
    (hr₂.frame_var "mask.count" (by decide)).trans hIυ.2.2
  have hiτ : τ.vars "mask.i" = i.val :=
    (hr₂.frame_var "mask.i" (by decide)).trans hiυ
  have htarget : SpernerQPTightMaskBuildRAM.maskBit q i.val =
      if slack q i ≤
        SpernerQPSlackThresholdCompareRAM.threshold q.D q.C
      then 1 else 0 := by
    rw [SpernerQPTightMaskBuildRAM.maskBit_eq q i,
      detected_eq_decide]
    split_ifs <;> simp_all
  have hbit : τ.vars "mask.bit" =
      SpernerQPTightMaskBuildRAM.maskBit q i.val := by
    rw [htarget]
    by_cases hle : slack q i ≤
        SpernerQPSlackThresholdCompareRAM.threshold q.D q.C
    · simp [hle, hbitCriterion.mpr hle]
    · have hz : τ.vars "mask.bit" = 0 := by
        have hne : τ.vars "mask.bit" ≠ 1 := by
          intro he
          exact hle (hbitCriterion.mp he)
        omega
      simp [hle, hz]
  exact ⟨τ, by simpa only [selectMaskBit] using hr₁.seq hr₂,
    ⟨hqτ, hbelowτ, hcountτ⟩, hiτ, hbit⟩

end FairDivision.FE.SpernerQPTightMaskOneRowRAM
