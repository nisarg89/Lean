import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Dual.SpernerQPTightMaskOneRowRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Dual.SpernerQPSlackThresholdTotalRAM
import Mathlib.Tactic

/-!
# Total one-row active-mask bit, including zero query caps

The rational row slack is supplied by a costed selector; the total
threshold comparator selects the zero or positive-scale case. This
version matches the pure total query preprocessor on every decoded
query, including `D=0` and `C=0`.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPTightMaskOneRowTotalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open FairDivision.FE

def selectMaskBitTotal (slackSelector : Com) : Com :=
  .seq slackSelector
    SpernerQPSlackThresholdTotalRAM.compareTotal

theorem selectMaskBitTotal_spec (B slackCost : ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (slackSelector : Com)
    (h1 : 1 < B) (hDB : q.D < B) (hCB : q.C < B)
    (hnum : ∀ i : Fin (spernerQPRowCount q.n q.m),
      (SpernerQPTightMaskOneRowRAM.slack q i).num.natAbs < B)
    (hden : ∀ i : Fin (spernerQPRowCount q.n q.m),
      (SpernerQPTightMaskOneRowRAM.slack q i).den < B)
    (hguard : 0 < q.D → 0 < q.C →
      ∀ i : Fin (spernerQPRowCount q.n q.m),
      2 * (SpernerQPSlackThresholdCompareRAM.scale q.D q.C) ^ 2 *
        ((SpernerQPTightMaskOneRowRAM.slack q i).num.natAbs + 1) +
        3 < B)
    (hslack : ∀ i : Fin (spernerQPRowCount q.n q.m),
      Spec B
        (fun σ => SpernerQPTightMaskBuildRAM.MaskBuildInvariant q σ ∧
          σ.vars "mask.i" = i.val)
        slackSelector
        (fun _ τ => SpernerQPTightMaskBuildRAM.MaskBuildInvariant q τ ∧
          τ.vars "mask.i" = i.val ∧
          FractionOutput (SpernerQPTightMaskOneRowRAM.slack q i) τ)
        slackCost) :
    ∀ i : Fin (spernerQPRowCount q.n q.m),
    Spec B
      (fun σ => SpernerQPTightMaskBuildRAM.MaskBuildInvariant q σ ∧
        σ.vars "mask.i" = i.val)
      (selectMaskBitTotal slackSelector)
      (fun _ τ => SpernerQPTightMaskBuildRAM.MaskBuildInvariant q τ ∧
        τ.vars "mask.i" = i.val ∧
        τ.vars "mask.bit" = SpernerQPTightMaskBuildRAM.maskBit q i.val)
      (slackCost + 80) := by
  intro i σ hσ
  obtain ⟨υ, hr₁, hIυ, hiυ, hslackυ⟩ :=
    hslack i σ hσ
  obtain ⟨τ, hr₂, hbitBound, hbitCriterion, _, _⟩ :=
    (SpernerQPSlackThresholdTotalRAM.compareTotal_spec
      B q.D q.C (SpernerQPTightMaskOneRowRAM.slack q i)
      h1 hDB hCB (hnum i) (hden i)
      (fun hD hC => hguard hD hC i))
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
  have hbelowτ := hIυ.2.1.of_eq
      (hr₂.frame_arr "fe.mask" (by decide))
      (hr₂.frame_var "mask.i" (by decide))
  have hcountτ : τ.vars "mask.count" =
      spernerQPRowCount q.n q.m :=
    (hr₂.frame_var "mask.count" (by decide)).trans hIυ.2.2
  have hiτ : τ.vars "mask.i" = i.val :=
    (hr₂.frame_var "mask.i" (by decide)).trans hiυ
  have htarget : SpernerQPTightMaskBuildRAM.maskBit q i.val =
      if SpernerQPTightMaskOneRowRAM.slack q i ≤
        SpernerQPSlackThresholdCompareRAM.threshold q.D q.C
      then 1 else 0 := by
    rw [SpernerQPTightMaskBuildRAM.maskBit_eq q i,
      SpernerQPTightMaskOneRowRAM.detected_eq_decide]
    split_ifs <;> simp_all
  have hbit : τ.vars "mask.bit" =
      SpernerQPTightMaskBuildRAM.maskBit q i.val := by
    rw [htarget]
    by_cases hle : SpernerQPTightMaskOneRowRAM.slack q i ≤
        SpernerQPSlackThresholdCompareRAM.threshold q.D q.C
    · simp [hle, hbitCriterion.mpr hle]
    · have hz : τ.vars "mask.bit" = 0 := by
        have hne : τ.vars "mask.bit" ≠ 1 := by
          intro he
          exact hle (hbitCriterion.mp he)
        omega
      simp [hle, hz]
  exact ⟨τ,
    by simpa only [selectMaskBitTotal] using hr₁.seq hr₂,
    ⟨hqτ, hbelowτ, hcountτ⟩, hiτ, hbit⟩

end FairDivision.FE.SpernerQPTightMaskOneRowTotalRAM
