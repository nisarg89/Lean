import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTRowEndpointsRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Construction.SpernerQPPaddedKKTMaskLocalRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPBaseCoefficientAdapterRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTSplitIndexRAM
import Lax109476Proofs.RamResultNegation
import Lax109476Proofs.RamPadSelector
import Mathlib.Tactic

/-!
# Concrete active-tightness KKT matrix entry

Only enabled tight rows and primal-coordinate columns contribute an
entry.  It is the negative of the literal FE row coefficient.  The
active bit comes from the fixed mask array built from exact slack tests.


-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace FairDivision.FE.SpernerQPPaddedKKTTightMatrixRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open FairDivision.FE
open SpernerQPBaseRowEndpointsRAM
open SpernerQPPaddedKKTRowEndpointsRAM

private def zero : Com :=
  Lax109476Proofs.RamPadSelector.constantFraction 0

def selectTightEntry : Com :=
  .ite (.lt (.var "base.unsplitCol") (.var "padded.V"))
    (.seq SpernerQPPaddedKKTMaskLocalRAM.readLocalMask
      (.ite (.eq (.var "base.mask") (.lit 1))
        (.seq
          (SpernerQPBaseCoefficientAdapterRAM.selectAt
            "padded.local" "base.unsplitCol")
          Lax109476Proofs.RamResultNegation.negateResult)
        zero))
    zero

theorem selectTightEntry_spec (B : ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (r : Fin (spernerQPRowCount q.n q.m))
    (c : Fin (SpernerQPPaddedKKTSplitIndexRAM.unsplitCount q.n q.m))
    (hRows : spernerQPRowCount q.n q.m < B)
    (hU : SpernerQPPaddedKKTSplitIndexRAM.unsplitCount
      q.n q.m < B)
    (h7 : 7 < B)
    (hEntryB : q.n + q.m +
      SpernerQPBaseRowKindRAM.baseLocal q.n q.m r.val < B) :
    Spec B
      (fun σ =>
        SpernerQPPaddedKKTMaskFlatDataBuilder.MaskedInvariant q σ ∧
        Endpoints q.n q.m σ ∧ PaddedEndpoints q.n q.m σ ∧
        σ.vars "padded.local" = r.val ∧
        σ.vars "base.unsplitCol" = c.val)
      selectTightEntry
      (fun _ τ => FractionOutput
        (if c.val < q.n + (q.m + q.n) then
          if q.maskNumeric r.val then
            -spernerQPBaseCoefficientNumeric q.n q.m r.val c.val
          else 0
        else 0) τ)
      421 := by
  have h1 : 1 < B := by omega
  have hcB : c.val < B := c.isLt.trans hU
  have hVB : q.n + (q.m + q.n) < B := by
    dsimp [SpernerQPPaddedKKTSplitIndexRAM.unsplitCount] at hU
    omega
  intro σ ⟨hI, hend, hpad, hlocal, hcol⟩
  have hec : (Expr.var "base.unsplitCol").evalB B σ =
      some c.val := by
    simpa only [hcol] using
      (evalB_var (B := B) (σ := σ) (x := "base.unsplitCol")
        (by rw [hcol]; exact hcB))
  have heV : (Expr.var "padded.V").evalB B σ =
      some (q.n + (q.m + q.n)) := by
    simpa only [hpad.1, SpernerQPPaddedKKTRowEndpointsRAM.baseVars] using
      (evalB_var (B := B) (σ := σ) (x := "padded.V")
        (by rw [hpad.1]; exact hVB))
  by_cases hcv : c.val < q.n + (q.m + q.n)
  · obtain ⟨υ, hr₁, hIυ, hendυ, hlocalυ, hmaskυ⟩ :=
      (SpernerQPPaddedKKTMaskLocalRAM.readLocalMask_spec
        B q r h1 hRows) σ ⟨hI, hend, hlocal⟩
    have hcolυ : υ.vars "base.unsplitCol" = c.val :=
      (hr₁.frame_var "base.unsplitCol" (by decide)).trans hcol
    have hbitB : υ.vars "base.mask" < B := by
      rw [hmaskυ]
      split_ifs <;> omega
    have hebit : (Expr.var "base.mask").evalB B υ =
        some (υ.vars "base.mask") := evalB_var hbitB
    have heone : (Expr.lit 1).evalB B υ = some 1 :=
      evalB_lit h1
    have houter : (Cond.lt (.var "base.unsplitCol")
        (.var "padded.V")).evalB B σ = some true := by
      simpa [hcv] using evalB_condLt hec heV
    by_cases hactive : q.maskNumeric r.val = true
    · have hbit1 : υ.vars "base.mask" = 1 := by
        simpa [hactive] using hmaskυ
      obtain ⟨τ₁, hr₂, hout₁⟩ :=
        (SpernerQPBaseCoefficientAdapterRAM.selectAt_spec
          B q.n q.m r c.val "padded.local" "base.unsplitCol"
          hRows h7 hcB hEntryB (by decide))
          υ ⟨hendυ, hIυ.1.1, hIυ.1.2.1,
            hlocalυ, hcolυ⟩
      obtain ⟨τ, hr₃, hout⟩ :=
        (Lax109476Proofs.RamResultNegation.negateResult_spec
          B (spernerQPBaseCoefficientNumeric
            q.n q.m r.val c.val) h1) τ₁ hout₁
      have hinner : (Cond.eq (.var "base.mask") (.lit 1)).evalB B υ =
          some true := by
        simpa [hbit1] using evalB_condEq hebit heone
      refine ⟨τ, ?_, ?_⟩
      · have hr := Run.ite_true (d := zero) houter
          (hr₁.seq (Run.ite_true (d := zero) hinner (hr₂.seq hr₃)))
        simpa only [selectTightEntry] using hr.mono (K' := 421) (by simp only [Cond.size,Expr.size]; omega)
      · simpa [hcv, hactive] using hout
    · have hbit0 : υ.vars "base.mask" = 0 := by
        simpa [hactive] using hmaskυ
      obtain ⟨τ, hr₂, hout⟩ :=
        (Lax109476Proofs.RamPadSelector.constantFraction_spec
          B 0 h1 (by omega)) υ True.intro
      have hinner : (Cond.eq (.var "base.mask") (.lit 1)).evalB B υ =
          some false := by
        simpa [hbit0] using evalB_condEq hebit heone
      refine ⟨τ, ?_, ?_⟩
      · have hr := Run.ite_true (d := zero) houter
          (hr₁.seq (Run.ite_false
            (c := .seq
              (SpernerQPBaseCoefficientAdapterRAM.selectAt
                "padded.local" "base.unsplitCol")
              Lax109476Proofs.RamResultNegation.negateResult)
            hinner hr₂))
        simpa only [selectTightEntry, zero] using
          hr.mono (K' := 421) (by simp only [Cond.size,Expr.size]; omega)
      · simpa [hcv, hactive] using hout
  · obtain ⟨τ, hr, hout⟩ :=
      (Lax109476Proofs.RamPadSelector.constantFraction_spec
        B 0 h1 (by omega)) σ True.intro
    have houter : (Cond.lt (.var "base.unsplitCol")
        (.var "padded.V")).evalB B σ = some false := by
      simpa [hcv] using evalB_condLt hec heV
    refine ⟨τ, ?_, ?_⟩
    · simpa only [selectTightEntry, zero] using
        (Run.ite_false
          (c := .seq SpernerQPPaddedKKTMaskLocalRAM.readLocalMask
            (.ite (.eq (.var "base.mask") (.lit 1))
              (.seq
                (SpernerQPBaseCoefficientAdapterRAM.selectAt
                  "padded.local" "base.unsplitCol")
                Lax109476Proofs.RamResultNegation.negateResult)
              zero))
          houter hr).mono (K' := 421)
            (by simp only [Cond.size,Expr.size]; omega)
    · simpa [hcv] using hout

end FairDivision.FE.SpernerQPPaddedKKTTightMatrixRAM
