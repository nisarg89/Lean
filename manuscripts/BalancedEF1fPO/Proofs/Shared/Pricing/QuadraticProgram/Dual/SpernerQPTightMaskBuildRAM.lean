import Mathlib.Data.List.GetD
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Construction.SpernerQPPaddedKKTMaskFlatDataBuilder
import Lax808846Proofs.Lib.Fill
import Lax109476Proofs.RamZeroArray
import Mathlib.Tactic

/-!
# Counted RAM construction of the FE active-row mask

A fixed row selector writes one Boolean bit into `mask.bit`. The imported
`Lib.Fill` prefix invariant then fills all `spernerQPRowCount` positions,
starting from any allocated array of that length. The exact arithmetic
for one slack comparison is isolated in the `hselector` premise; the loop
itself has a proved linear cost and produces the same mask word consumed
by the padded KKT LP selector.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPTightMaskBuildRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax808846Proofs.Reasoning.Lib
open Lax808846Proofs.Reasoning.Lib.Fill
open FairDivision.FE

private def count (q : SpernerQPPaddedKKTQuery) : ℕ :=
  spernerQPRowCount q.n q.m

private def target (q : SpernerQPPaddedKKTQuery) : List ℕ :=
  SpernerQPPaddedKKTMaskReadRAM.bitWord
    (spernerQPDetectedTightMaskWord
      q.v q.rho q.M₀ q.w q.x q.D q.C)

def maskBit (q : SpernerQPPaddedKKTQuery) (i : ℕ) : ℕ :=
  (target q).getD i 0

private theorem target_length (q : SpernerQPPaddedKKTQuery) :
    (target q).length = count q := by
  simp [target, count, SpernerQPPaddedKKTMaskReadRAM.bitWord,
    spernerQPDetectedTightMaskWord_length]

private theorem bit_lt (q : SpernerQPPaddedKKTQuery)
    (B i : ℕ) (hB : 1 < B) (hi : i < count q) :
    maskBit q i < B := by
  have ht : i < (target q).length := by
    simpa only [target_length] using hi
  rw [maskBit, List.getD_eq_getElem _ _ ht]
  simp [target, SpernerQPPaddedKKTMaskReadRAM.bitWord,
    List.getElem_map]
  split_ifs <;> omega

/-- The numeric cell is precisely the Boolean tight-row decision. -/
theorem maskBit_eq (q : SpernerQPPaddedKKTQuery)
    (i : Fin (count q)) :
    maskBit q i.val =
      if spernerQPDetectedTightMask q.v q.rho q.M₀ q.w
        q.x q.D q.C i then 1 else 0 := by
  have hlen : i.val < (target q).length := by
    simpa only [target_length] using i.isLt
  rw [maskBit, List.getD_eq_getElem _ _ hlen]
  simp [target, SpernerQPPaddedKKTMaskReadRAM.bitWord,
    spernerQPDetectedTightMaskWord, List.getElem_ofFn] <;> rfl

/-- Query memory, the partially filled mask, and its fixed row count. -/
def MaskBuildInvariant (q : SpernerQPPaddedKKTQuery)
    (σ : Env) : Prop :=
  q.Represented σ ∧
    Below "fe.mask" "mask.i" (count q) (maskBit q) σ ∧
    σ.vars "mask.count" = count q

/-- The generic loop calls an exact one-row bit selector and then stores
its bit in the numbered position. -/
def buildMask (selector : Com) : Com :=
  .seq (.assign "mask.i" (.lit 0))
    (.while (.lt (.var "mask.i") (.var "mask.count"))
      (.seq selector
        (Lib.Fill.put "fe.mask" "mask.i" (.var "mask.bit"))))

theorem buildMask_spec (B selectorCost : ℕ)
    (q : SpernerQPPaddedKKTQuery) (selector : Com)
    (hB : 1 < B) (hNB : count q < B)
    (hselector : ∀ i : Fin (count q),
      Spec B
        (fun σ => MaskBuildInvariant q σ ∧ σ.vars "mask.i" = i.val)
        selector
        (fun _ τ => MaskBuildInvariant q τ ∧
          τ.vars "mask.i" = i.val ∧
          τ.vars "mask.bit" = maskBit q i.val)
        selectorCost) :
    Spec B
      (fun σ => q.Represented σ ∧
        (σ.arrs "fe.mask").length = count q ∧
        σ.vars "mask.count" = count q)
      (buildMask selector)
      (fun _ τ => q.Represented τ ∧
        SpernerQPPaddedKKTMaskReadRAM.MaskRepresented q τ ∧
        τ.vars "mask.i" = count q)
      ((selectorCost + 11) * count q + 6) := by
  have hstep : Spec B
      (fun σ => MaskBuildInvariant q σ ∧
        σ.vars "mask.i" < count q)
      (.seq selector
        (Lib.Fill.put "fe.mask" "mask.i" (.var "mask.bit")))
      (fun σ τ => MaskBuildInvariant q τ ∧
        τ.vars "mask.i" = σ.vars "mask.i" + 1)
      (selectorCost + 7) := by
    intro σ ⟨hI, hi⟩
    let i : Fin (count q) := ⟨σ.vars "mask.i", hi⟩
    obtain ⟨υ, hr₁, hIυ, hiυ, hbitυ⟩ :=
      hselector i σ ⟨hI, rfl⟩
    have hfill :
        Below "fe.mask" "mask.i" (count q) (maskBit q) υ :=
      hIυ.2.1
    have hlt : υ.vars "mask.i" < count q := by
      simpa [hiυ] using i.isLt
    have hbitB : υ.vars "mask.bit" < B := by
      rw [hbitυ]
      exact bit_lt q B i.val hB i.isLt
    have hebit : υ.vars "mask.bit" =
        maskBit q (υ.vars "mask.i") := by
      rw [hbitυ, hiυ]
    have he : (Expr.var "mask.bit").evalB B υ =
        some (maskBit q (υ.vars "mask.i")) := by
      simpa only [hebit] using
        (evalB_var (B := B) (σ := υ) (x := "mask.bit") hbitB)
    obtain ⟨τ, hr₂, hfillτ, hiτ⟩ :=
      (Lib.Fill.put_spec B (count q) "fe.mask" "mask.i"
        (.var "mask.bit") (maskBit q)
        (fun ρ => ρ = υ) (by
          intro ρ hρ
          subst ρ
          exact ⟨hfill, hlt⟩)
        hNB (by
          intro ρ hρ
          subst ρ
          exact he)) υ rfl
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
    have hcountτ : τ.vars "mask.count" = count q :=
      (hr₂.frame_var "mask.count" (by decide)).trans hIυ.2.2
    exact ⟨τ, by simpa only [Expr.size] using hr₁.seq hr₂,
      ⟨hqτ, hfillτ, hcountτ⟩, by
        simpa [i, hiυ] using hiτ⟩
  have hlo := Spec.forRangeZero "mask.i" "mask.count"
    (MaskBuildInvariant q) (count q) (selectorCost + 7)
    hNB (fun _ h => h.2.1.le) (fun _ h => h.2.2) hstep
  intro σ ⟨hq, hlen, hcount⟩
  have hzero : MaskBuildInvariant q
      (σ.setVar "mask.i" 0) := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [SpernerQPPaddedKKTQuery.Represented,
        Lax109476Proofs.RamRationalArrays.Represents, Env.setVar] using hq
    · obtain ⟨g, hg⟩ :=
        Lax109476Proofs.RamZeroArray.exists_arrOf
          (σ.arrs "fe.mask") (count q) hlen
      exact Lib.Fill.below_zero
        (by simpa only [arrs_setVar] using hg)
        (by simp)
    · simpa [Env.setVar] using hcount
  obtain ⟨τ, hr, hIτ, hiτ⟩ := hlo σ hzero
  obtain ⟨g, harr, hg⟩ := hIτ.2.1.done hiτ
  have htarget : arrOf (count q) (maskBit q) = target q := by
    apply List.ext_getElem
    · simp [target_length]
    · intro j hj ht
      simp only [arrOf, List.getElem_map, List.getElem_range]
      exact List.getD_eq_getElem (target q) 0 ht
  have hmask : SpernerQPPaddedKKTMaskReadRAM.MaskRepresented q τ := by
    change τ.arrs "fe.mask" = target q
    calc
      τ.arrs "fe.mask" = arrOf (count q) g := harr
      _ = arrOf (count q) (maskBit q) :=
        arrOf_congr (fun j hj => hg j hj)
      _ = target q := htarget
  exact ⟨τ, by simpa [buildMask] using hr,
    hIτ.1, hmask, hiτ⟩

end FairDivision.FE.SpernerQPTightMaskBuildRAM
