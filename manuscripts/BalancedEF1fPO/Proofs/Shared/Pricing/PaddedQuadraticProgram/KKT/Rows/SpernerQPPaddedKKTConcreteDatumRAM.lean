import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTFlatMatrixEntryRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTFlatRhsEntryRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTFlatDatumBranchRAM
import Mathlib.Tactic

/-!
# Concrete flat FE KKT LP datum selector

The matrix branch uses all six padded KKT row families and both split
column signs. The RHS branch uses its six row families. The objective
block is zero. The loop invariant is strengthened by a frame proof:
every datum request retains the FE input and the detected active mask.


-/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace FairDivision.FE.SpernerQPPaddedKKTConcreteDatumRAM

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

def selectConcreteDatum : Com :=
  SpernerQPPaddedKKTFlatDatumBranchRAM.selectFlatDatum
    SpernerQPPaddedKKTFlatMatrixEntryRAM.selectFlatMatrixEntry
    SpernerQPPaddedKKTFlatRhsEntryRAM.selectFlatRhsEntry

def selectorCost (H : ℕ) : ℕ :=
  54 + max (max (72 * (4 * H ^ 5).size + 137) 421 + 254)
    (max (360 * (4 * H ^ 5).size + 856) 6)

private theorem query_frame {B K : ℕ} {c : Com}
    {σ τ : Env} (q : SpernerQPPaddedKKTQuery)
    (hq : q.Represented σ) (hr : Run B c σ τ K)
    (hf : ∀ f ∈ ["fe.n", "fe.m", "fe.D", "fe.C"],
      f ∉ c.wvars)
    (ha : ∀ a ∈ ["fe.v", "fe.rho", "fe.M0", "fe.lam",
        "fe.w", "fe.xi", "fe.price", "fe.positiveXi"],
      ∀ suffix ∈ [".s", ".n", ".d"],
        a ++ suffix ∉ c.warrs) : q.Represented τ :=
  q.represented_frame hq hr hf ha

private theorem mask_frame {B K : ℕ} {c : Com}
    {σ τ : Env} (q : SpernerQPPaddedKKTQuery)
    (hm : SpernerQPPaddedKKTMaskReadRAM.MaskRepresented q σ)
    (hr : Run B c σ τ K)
    (ha : "fe.mask" ∉ c.warrs) :
    SpernerQPPaddedKKTMaskReadRAM.MaskRepresented q τ := by
  calc
    τ.arrs "fe.mask" = σ.arrs "fe.mask" := hr.frame_arr _ ha
    _ = _ := hm

set_option maxRecDepth 4096 in
/-- The exact value and all data-builder frame obligations are supplied
by the concrete fixed command. -/
theorem selectConcreteDatum_spec (B H : ℕ)
    (q : SpernerQPPaddedKKTQuery) (i : Fin (L q))
    (hH : 1 ≤ H) (hn : q.n ≤ H)
    (hρ : Height q.rho H)
    (hw : ∀ j, Height (q.w j) H)
    (hv : ∀ j g, Height (q.v j g) H)
    (hM₀ : Height q.M₀ H)
    (hlam : Height q.lam (4 * H ^ 5))
    (hFlatB : L q < B) (h7 : 7 < B)
    (hWord : 2 * (4 * H ^ 5) ^ 2 + 3 < B)
    (hEntry : ∀ r : Fin (spernerQPRowCount q.n q.m),
      q.n + q.m +
        SpernerQPBaseRowKindRAM.baseLocal q.n q.m r.val < B) :
    Spec B
      (fun σ =>
        SpernerQPPaddedKKTMaskFlatDataBuilder.MaskedInvariant q σ ∧
        σ.vars "fe.rows" = R q ∧ σ.vars "fe.split" = S q ∧
        σ.vars "build.i" = i.val ∧ σ.vars "build.count" = L q)
      selectConcreteDatum
      (fun _ τ =>
        SpernerQPPaddedKKTMaskFlatDataBuilder.MaskedInvariant q τ ∧
        FractionOutput (q.numericDatum i.val) τ)
      (selectorCost H) := by
  have h2 : 2 < B := by omega
  have hplain :=
    (SpernerQPPaddedKKTFlatDatumBranchRAM.selectFlatDatum_spec
      q B
      (max (72 * (4 * H ^ 5).size + 137) 421 + 254)
      (360 * (4 * H ^ 5).size + 856)
      SpernerQPPaddedKKTFlatMatrixEntryRAM.selectFlatMatrixEntry
      SpernerQPPaddedKKTFlatRhsEntryRAM.selectFlatRhsEntry
      h2 hFlatB
      (by
        intro j hj
        exact SpernerQPPaddedKKTFlatMatrixEntryRAM.selectFlatMatrixEntry_spec
          B (4 * H ^ 5) q j hj hFlatB h7 hWord hlam hEntry)
      (by
        intro j hj
        exact SpernerQPPaddedKKTFlatRhsEntryRAM.selectFlatRhsEntry_spec
          B H q j hj hH hn hρ hw hv hM₀ hFlatB h7 hWord)) i
  intro σ hσ
  obtain ⟨τ, hr, hout⟩ := hplain σ hσ
  have hqτ : q.Represented τ :=
    query_frame q hσ.1.1 hr
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> decide)
      (by
        intro a ha suffix hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hs
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hs with rfl | rfl | rfl <;> decide)
  have hmτ : SpernerQPPaddedKKTMaskReadRAM.MaskRepresented q τ :=
    mask_frame q hσ.1.2 hr (by decide)
  exact ⟨τ, by simpa only [selectConcreteDatum, selectorCost] using hr,
    ⟨hqτ, hmτ⟩, hout⟩

set_option maxRecDepth 4096 in
/-- The builder index and count are loop invariants of the selector. -/
theorem selectConcreteDatum_frame :
    "build.i" ∉ selectConcreteDatum.wvars ∧
    "build.count" ∉ selectConcreteDatum.wvars ∧
    (∀ suffix ∈ Lax109476Proofs.RamCopy.suffixes,
      "fe.lp" ++ suffix ∉ selectConcreteDatum.warrs) := by
  constructor
  · decide
  constructor
  · decide
  · intro suffix hs
    simp only [Lax109476Proofs.RamCopy.suffixes,
      List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> decide

end FairDivision.FE.SpernerQPPaddedKKTConcreteDatumRAM
