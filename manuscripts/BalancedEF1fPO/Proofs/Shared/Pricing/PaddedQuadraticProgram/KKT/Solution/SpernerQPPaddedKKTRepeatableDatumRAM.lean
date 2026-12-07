import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTConcreteDatumRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTParserCountsRAM
import Mathlib.Tactic

/-!
# Repeatable FE KKT LP datum request

The generic vector builder preserves its input invariant, but does not
promise that scratch dimension registers survive each indexed request.
This wrapper recomputes the two padded LP dimensions from retained `n,m`
before every concrete datum request. It therefore meets the exact
per-iteration builder interface without an unstated loop invariant.


-/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace FairDivision.FE.SpernerQPPaddedKKTRepeatableDatumRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.FE

private def R (q : SpernerQPPaddedKKTQuery) :=
  spernerQPPaddedKKTRowCount q.n q.m
private def S (q : SpernerQPPaddedKKTQuery) :=
  spernerQPPaddedKKTSplitCount q.n q.m
private def L (q : SpernerQPPaddedKKTQuery) :=
  R q * S q + R q + S q

def selectRepeatableDatum : Com :=
  .seq SpernerQPPaddedKKTParserCountsRAM.initializeCounts
    SpernerQPPaddedKKTConcreteDatumRAM.selectConcreteDatum

def repeatableCost (H : ℕ) : ℕ :=
  100 + SpernerQPPaddedKKTConcreteDatumRAM.selectorCost H

theorem selectRepeatableDatum_spec (B H : ℕ)
    (q : SpernerQPPaddedKKTQuery) (i : Fin (L q))
    (hH : 1 ≤ H) (hn : q.n ≤ H) (hm : q.m ≤ H)
    (hρ : Height q.rho H)
    (hw : ∀ j, Height (q.w j) H)
    (hv : ∀ j g, Height (q.v j g) H)
    (hM₀ : Height q.M₀ H)
    (hlam : Height q.lam (4 * H ^ 5))
    (hFlatB : L q < B) (h7 : 7 < B)
    (hCountGuard : 100 * (H + 4) ^ 2 < B)
    (hWord : 2 * (4 * H ^ 5) ^ 2 + 3 < B)
    (hEntry : ∀ r : Fin (spernerQPRowCount q.n q.m),
      q.n + q.m +
        SpernerQPBaseRowKindRAM.baseLocal q.n q.m r.val < B) :
    Spec B
      (fun σ =>
        SpernerQPPaddedKKTMaskFlatDataBuilder.MaskedInvariant q σ ∧
        σ.vars "build.i" = i.val ∧
        σ.vars "build.count" = L q)
      selectRepeatableDatum
      (fun _ τ =>
        SpernerQPPaddedKKTMaskFlatDataBuilder.MaskedInvariant q τ ∧
        FractionOutput (q.numericDatum i.val) τ)
      (repeatableCost H) := by
  intro σ ⟨⟨hq, hmask⟩, hi, hcount⟩
  obtain ⟨υ, hr₁, hrows, hsplit, _⟩ :=
    (SpernerQPPaddedKKTParserCountsRAM.initializeCounts_spec
      B q.n q.m H hn hm hCountGuard)
      σ ⟨hq.1, hq.2.1⟩
  have hqυ : q.Represented υ :=
    q.represented_frame hq hr₁
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> decide)
      (by
        intro a ha suffix hs
        change a ++ suffix ∉ ([] : List String)
        simp)
  have hmaskυ : SpernerQPPaddedKKTMaskReadRAM.MaskRepresented q υ := by
    calc
      υ.arrs "fe.mask" = σ.arrs "fe.mask" :=
        hr₁.frame_arr _ (by decide)
      _ = _ := hmask
  have hiυ : υ.vars "build.i" = i.val :=
    (hr₁.frame_var "build.i" (by decide)).trans hi
  have hcountυ : υ.vars "build.count" = L q :=
    (hr₁.frame_var "build.count" (by decide)).trans hcount
  obtain ⟨τ, hr₂, hout⟩ :=
    (SpernerQPPaddedKKTConcreteDatumRAM.selectConcreteDatum_spec
      B H q i hH hn hρ hw hv hM₀ hlam hFlatB
      h7 hWord hEntry)
      υ ⟨⟨hqυ, hmaskυ⟩, hrows, hsplit, hiυ, hcountυ⟩
  exact ⟨τ, by
    have hr := hr₁.seq hr₂
    simpa only [selectRepeatableDatum, repeatableCost] using hr,
    hout⟩

set_option maxRecDepth 4096 in
theorem selectRepeatableDatum_frame :
    "build.i" ∉ selectRepeatableDatum.wvars ∧
    "build.count" ∉ selectRepeatableDatum.wvars ∧
    (∀ suffix ∈ Lax109476Proofs.RamCopy.suffixes,
      "fe.lp" ++ suffix ∉ selectRepeatableDatum.warrs) ∧
    selectRepeatableDatum.NoWrite := by
  constructor
  · decide
  constructor
  · decide
  constructor
  · intro suffix hs
    simp only [Lax109476Proofs.RamCopy.suffixes,
      List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> decide
  · decide

end FairDivision.FE.SpernerQPPaddedKKTRepeatableDatumRAM
