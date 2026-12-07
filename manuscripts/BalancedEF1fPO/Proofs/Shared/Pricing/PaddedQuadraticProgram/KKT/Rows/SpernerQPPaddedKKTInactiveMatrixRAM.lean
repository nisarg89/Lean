import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTRowEndpointsRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Construction.SpernerQPPaddedKKTMaskLocalRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Matrix.SpernerQPPaddedKKTUnitMatrixRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTSplitIndexRAM
import Lax109476Proofs.RamPadSelector
import Mathlib.Tactic

/-!
# Concrete inactive-zero multiplier matrix entry

An inactive base row has coefficient `-1` in its matching multiplier
column and zero elsewhere.  An active row's whole inactive-zero block
is zero.  The detected mask is read once for a multiplier column.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTInactiveMatrixRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open FairDivision.FE
open SpernerQPBaseRowEndpointsRAM
open SpernerQPPaddedKKTRowEndpointsRAM

private def zero : Com :=
  Lax109476Proofs.RamPadSelector.constantFraction 0

def selectInactiveEntry : Com :=
  .ite (.lt (.var "base.unsplitCol") (.var "padded.V"))
    zero
    (.seq SpernerQPPaddedKKTMaskLocalRAM.readLocalMask
      (.ite (.eq (.var "base.mask") (.lit 1))
        zero SpernerQPPaddedKKTUnitMatrixRAM.negativeUnit))

theorem selectInactiveEntry_spec (B : ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (r : Fin (spernerQPRowCount q.n q.m))
    (c : Fin (SpernerQPPaddedKKTSplitIndexRAM.unsplitCount q.n q.m))
    (hRows : spernerQPRowCount q.n q.m < B)
    (hU : SpernerQPPaddedKKTSplitIndexRAM.unsplitCount
      q.n q.m < B) (h1 : 1 < B) :
    Spec B
      (fun σ =>
        SpernerQPPaddedKKTMaskFlatDataBuilder.MaskedInvariant q σ ∧
        Endpoints q.n q.m σ ∧ PaddedEndpoints q.n q.m σ ∧
        σ.vars "padded.local" = r.val ∧
        σ.vars "base.unsplitCol" = c.val)
      selectInactiveEntry
      (fun _ τ => FractionOutput
        (if c.val < q.n + (q.m + q.n) then 0
        else if q.maskNumeric r.val then 0
        else if r.val = c.val - (q.n + (q.m + q.n))
          then (-1 : ℚ) else 0) τ)
      35 := by
  have hcB : c.val < B := c.isLt.trans hU
  have hVB : q.n + (q.m + q.n) < B := by
    dsimp [SpernerQPPaddedKKTSplitIndexRAM.unsplitCount] at hU
    omega
  have hrB : r.val < B := r.isLt.trans hRows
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
  · obtain ⟨τ, hr, hout⟩ :=
      (Lax109476Proofs.RamPadSelector.constantFraction_spec
        B 0 h1 (by omega)) σ True.intro
    have houter : (Cond.lt (.var "base.unsplitCol")
        (.var "padded.V")).evalB B σ = some true := by
      simpa [hcv] using evalB_condLt hec heV
    refine ⟨τ, ?_, ?_⟩
    · simpa only [selectInactiveEntry, zero] using
        (Run.ite_true houter hr).mono (K' := 35) (by decide)
    · simpa [hcv] using hout
  · obtain ⟨υ, hr₁, _, _, hlocalυ, hmaskυ⟩ :=
      (SpernerQPPaddedKKTMaskLocalRAM.readLocalMask_spec
        B q r h1 hRows) σ ⟨hI, hend, hlocal⟩
    have hcolυ : υ.vars "base.unsplitCol" = c.val :=
      (hr₁.frame_var "base.unsplitCol" (by decide)).trans hcol
    have hVυ : υ.vars "padded.V" = q.n + (q.m + q.n) :=
      (hr₁.frame_var "padded.V" (by decide)).trans hpad.1
    have hbitB : υ.vars "base.mask" < B := by
      rw [hmaskυ]
      split_ifs <;> omega
    have hebit : (Expr.var "base.mask").evalB B υ =
        some (υ.vars "base.mask") := evalB_var hbitB
    have heone : (Expr.lit 1).evalB B υ = some 1 :=
      evalB_lit h1
    have houter : (Cond.lt (.var "base.unsplitCol")
        (.var "padded.V")).evalB B σ = some false := by
      simpa [hcv] using evalB_condLt hec heV
    by_cases hactive : q.maskNumeric r.val = true
    · have hbit1 : υ.vars "base.mask" = 1 := by
        simpa [hactive] using hmaskυ
      obtain ⟨τ, hr₂, hout⟩ :=
        (Lax109476Proofs.RamPadSelector.constantFraction_spec
          B 0 h1 (by omega)) υ True.intro
      have hinner : (Cond.eq (.var "base.mask") (.lit 1)).evalB B υ =
          some true := by
        simpa [hbit1] using evalB_condEq hebit heone
      refine ⟨τ, ?_, ?_⟩
      · have hr := Run.ite_false (c := zero) houter
          (hr₁.seq (Run.ite_true
            (d := SpernerQPPaddedKKTUnitMatrixRAM.negativeUnit) hinner hr₂))
        simpa only [selectInactiveEntry, zero] using
          hr.mono (K' := 35) (by decide)
      · simpa [hcv, hactive] using hout
    · have hbit0 : υ.vars "base.mask" = 0 := by
        simpa [hactive] using hmaskυ
      obtain ⟨τ, hr₂, hout⟩ :=
        (SpernerQPPaddedKKTUnitMatrixRAM.negativeUnit_spec
          B r.val c.val (q.n + (q.m + q.n))
          h1 hrB hcB hVB (by omega))
          υ ⟨hlocalυ, hcolυ, hVυ⟩
      have hinner : (Cond.eq (.var "base.mask") (.lit 1)).evalB B υ =
          some false := by
        simpa [hbit0] using evalB_condEq hebit heone
      refine ⟨τ, ?_, ?_⟩
      · have hr := Run.ite_false (c := zero) houter
          (hr₁.seq (Run.ite_false (c := zero) hinner hr₂))
        simpa only [selectInactiveEntry] using
          hr.mono (K' := 35) (by decide)
      · simpa [hcv, hactive] using hout

end FairDivision.FE.SpernerQPPaddedKKTInactiveMatrixRAM
