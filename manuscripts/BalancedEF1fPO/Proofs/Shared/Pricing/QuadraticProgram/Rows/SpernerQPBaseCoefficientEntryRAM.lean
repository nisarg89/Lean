import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPBaseCoefficientSelectorRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPBaseRowKindBounds
import Mathlib.Tactic

/-!
# Concrete coefficient of one numbered literal FE QP row

The eight-family row classifier feeds the fixed coefficient selector.
This is the transpose-ready primitive used by the padded KKT matrix
producer.  The explicit `n+m+local<B` guard covers its largest
intermediate column index.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPBaseCoefficientEntryRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open FairDivision.FE
open SpernerQPBaseRowEndpointsRAM
open SpernerQPBaseRowKindRAM

def selectBaseEntry : Com :=
  .seq classifyBaseRow
    SpernerQPBaseCoefficientSelectorRAM.selectBaseCoefficient

theorem selectBaseEntry_spec (B n m : ℕ)
    (r : Fin (spernerQPRowCount n m)) (c : ℕ)
    (hRows : spernerQPRowCount n m < B)
    (h7 : 7 < B) (hColB : c < B)
    (hEntryB : n + m + baseLocal n m r.val < B) :
    Spec B
      (fun σ => Endpoints n m σ ∧
        σ.vars "fe.n" = n ∧ σ.vars "fe.m" = m ∧
        σ.vars "base.row" = r.val ∧ σ.vars "base.col" = c)
      selectBaseEntry
      (fun _ τ => FractionOutput
        (spernerQPBaseCoefficientNumeric n m r.val c) τ)
      400 := by
  have hnB : n < B := by
    dsimp [spernerQPRowCount] at hRows
    omega
  have hmB : m < B := by
    dsimp [spernerQPRowCount] at hRows
    omega
  have hlocalB : baseLocal n m r.val < B :=
    (baseLocal_le n m r.val).trans_lt (r.isLt.trans hRows)
  have hfinal : baseKind n m r.val = 7 → 0 < n + m := by
    intro hk
    have hlast := (kind_seven_iff n m r.val r.isLt).mp hk
    have hr := r.isLt
    dsimp [spernerQPRowCount] at hr
    omega
  intro σ ⟨hend, hn, hm, hrow, hcol⟩
  obtain ⟨υ, hr₁, _, _, hk, hl⟩ :=
    (classifyBaseRow_spec B n m r hRows h7)
      σ ⟨hend, hrow⟩
  have hnυ : υ.vars "fe.n" = n :=
    (hr₁.frame_var "fe.n" (by decide)).trans hn
  have hmυ : υ.vars "fe.m" = m :=
    (hr₁.frame_var "fe.m" (by decide)).trans hm
  have hcolυ : υ.vars "base.col" = c :=
    (hr₁.frame_var "base.col" (by decide)).trans hcol
  obtain ⟨τ, hr₂, hout⟩ :=
    (SpernerQPBaseCoefficientSelectorRAM.selectBaseCoefficient_spec
      B n m (baseKind n m r.val) (baseLocal n m r.val) c
      h7 (baseKind_le_seven n m r.val) hnB hmB hlocalB
      hColB hEntryB hfinal)
      υ ⟨hnυ, hmυ, hk, hl, hcolυ⟩
  refine ⟨τ, ?_, ?_⟩
  · simpa only [selectBaseEntry] using hr₁.seq hr₂
  · simpa only [spernerQPBaseCoefficientByKind_correct] using hout

end FairDivision.FE.SpernerQPBaseCoefficientEntryRAM
