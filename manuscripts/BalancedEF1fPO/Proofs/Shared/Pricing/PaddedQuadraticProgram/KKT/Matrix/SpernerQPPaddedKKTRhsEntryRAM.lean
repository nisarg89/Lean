import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Matrix.SpernerQPPaddedKKTRhsByKind
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTRowKindBounds
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Matrix.SpernerQPPaddedKKTRhsPrimalRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Matrix.SpernerQPPaddedKKTRhsStationarityRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Matrix.SpernerQPPaddedKKTRhsTightRAM
import Lax109476Proofs.RamPadSelector
import Mathlib.Tactic

/-!
# Concrete six-family padded KKT RHS entry selector

The command uses the existing row classifier and exact FE RHS producers.
The multiplier and inactive-zero families emit zero.  All branches are
fixed depth; only the valuation-dependent primal/tight branch carries a
nonconstant arithmetic cost.


-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FairDivision.FE.SpernerQPPaddedKKTRhsEntryRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.FE
open SpernerQPBaseRowEndpointsRAM
open SpernerQPPaddedKKTRowEndpointsRAM
open SpernerQPPaddedKKTRowKindRAM

private def zero : Com :=
  Lax109476Proofs.RamPadSelector.constantFraction 0

def selectByKind : Com :=
  .ite (.eq (.var "padded.kind") (.lit 0))
    SpernerQPPaddedKKTRhsPrimalRAM.selectPrimalRhs
  (.ite (.eq (.var "padded.kind") (.lit 1)) zero
  (.ite (.eq (.var "padded.kind") (.lit 2))
    SpernerQPPaddedKKTRhsStationarityRAM.selectLowerRhs
  (.ite (.eq (.var "padded.kind") (.lit 3))
    SpernerQPPaddedKKTRhsStationarityRAM.selectUpperRhs
  (.ite (.eq (.var "padded.kind") (.lit 4))
    SpernerQPPaddedKKTRhsTightRAM.selectTightRhs zero))))

def selectRhsEntry : Com :=
  .seq classifyPaddedRow selectByKind

private theorem classify_masked_spec (B : ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (row : Fin (spernerQPPaddedKKTRowCount q.n q.m))
    (hRows : spernerQPPaddedKKTRowCount q.n q.m < B)
    (h5 : 5 < B) :
    Spec B
      (fun σ =>
        SpernerQPPaddedKKTMaskFlatDataBuilder.MaskedInvariant q σ ∧
        Endpoints q.n q.m σ ∧ PaddedEndpoints q.n q.m σ ∧
        σ.vars "select.row" = row.val)
      classifyPaddedRow
      (fun _ τ =>
        SpernerQPPaddedKKTMaskFlatDataBuilder.MaskedInvariant q τ ∧
        Endpoints q.n q.m τ ∧ PaddedEndpoints q.n q.m τ ∧
        τ.vars "select.row" = row.val ∧
        τ.vars "padded.kind" = paddedKind q.n q.m row.val ∧
        τ.vars "padded.local" = paddedLocal q.n q.m row.val)
      80 := by
  intro σ ⟨⟨hq, hmask⟩, hend, hpad, hrow⟩
  obtain ⟨τ, hr, hendτ, hpadτ, hrowτ, hkindτ, hlocalτ⟩ :=
    (classifyPaddedRow_spec B q.n q.m row hRows h5)
      σ ⟨hend, hpad, hrow⟩
  have hqτ : q.Represented τ :=
    q.represented_frame hq hr
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> decide)
      (by
        intro a ha suffix hs
        change a ++ suffix ∉ ([] : List String)
        simp)
  have hmaskτ : SpernerQPPaddedKKTMaskReadRAM.MaskRepresented q τ := by
    calc
      τ.arrs "fe.mask" = σ.arrs "fe.mask" :=
        hr.frame_arr _ (by decide)
      _ = _ := hmask
  exact ⟨τ, hr, ⟨hqτ, hmaskτ⟩, hendτ, hpadτ,
    hrowτ, hkindτ, hlocalτ⟩

/-- Exact RHS datum and uniform cost for every padded row. -/
theorem selectRhsEntry_spec (B H : ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (row : Fin (spernerQPPaddedKKTRowCount q.n q.m))
    (hH : 1 ≤ H) (hn : q.n ≤ H)
    (hρ : Height q.rho H)
    (hw : ∀ i, Height (q.w i) H)
    (hv : ∀ i g, Height (q.v i g) H)
    (hM₀ : Height q.M₀ H)
    (hRows : spernerQPPaddedKKTRowCount q.n q.m < B)
    (h5 : 5 < B) (h7 : 7 < B)
    (hWord : 2 * (4 * H ^ 5) ^ 2 + 3 < B) :
    Spec B
      (fun σ =>
        SpernerQPPaddedKKTMaskFlatDataBuilder.MaskedInvariant q σ ∧
        Endpoints q.n q.m σ ∧ PaddedEndpoints q.n q.m σ ∧
        σ.vars "select.row" = row.val)
      selectRhsEntry
      (fun _ τ => FractionOutput (q.rhsNumeric row.val) τ)
      (360 * (4 * H ^ 5).size + 750) := by
  have hRowB : spernerQPRowCount q.n q.m < B := by
    dsimp [spernerQPPaddedKKTRowCount] at hRows
    omega
  have hnB : q.n < B := by
    dsimp [spernerQPPaddedKKTRowCount, spernerQPRowCount] at hRows
    omega
  have hmB : q.m < B := by
    dsimp [spernerQPPaddedKKTRowCount, spernerQPRowCount] at hRows
    omega
  let k := paddedKind q.n q.m row.val
  let l := paddedLocal q.n q.m row.val
  have hkB : k < B := (paddedKind_le_five _ _ _).trans_lt h5
  have hlB : l < B :=
    (paddedLocal_le _ _ _).trans_lt (row.isLt.trans hRows)
  have hbounds := SpernerQPPaddedKKTRowKindBounds.local_bounds
    q.n q.m row
  have hval : spernerQPPaddedKKTRhsByKind q k l =
      q.rhsNumeric row.val := by
    simpa only [k, l] using
      spernerQPPaddedKKTRhsByKind_correct q row
  intro σ hσ
  obtain ⟨υ, hr₁, hI, hend, hpad, hrow, hkind, hlocal⟩ :=
    (classify_masked_spec B q row hRows h5) σ hσ
  have he : (Expr.var "padded.kind").evalB B υ = some k := by
    simpa only [hkind] using
      (evalB_var (B := B) (σ := υ) (x := "padded.kind")
        (by rw [hkind]; exact hkB))
  have hcondTrue (j : ℕ) (hj : j < B) (hkj : k = j) :
      (Cond.eq (.var "padded.kind") (.lit j)).evalB B υ =
        some true := by
    simpa [hkj] using evalB_condEq he (evalB_lit hj)
  have hcondFalse (j : ℕ) (hj : j < B) (hkj : k ≠ j) :
      (Cond.eq (.var "padded.kind") (.lit j)).evalB B υ =
        some false := by
    simpa [hkj] using evalB_condEq he (evalB_lit hj)
  by_cases hk0 : k = 0
  · let r : Fin (spernerQPRowCount q.n q.m) :=
      ⟨l, hbounds.1 hk0⟩
    obtain ⟨τ, hr₂, _, hout⟩ :=
      (SpernerQPPaddedKKTRhsPrimalRAM.selectPrimalRhs_spec
        B H q r hH hn hρ hw hv hM₀ hRowB h7 hWord)
        υ ⟨hI.1, hend, by simpa only [r] using hlocal⟩
    have hc := hcondTrue 0 (by omega) hk0
    refine ⟨τ, ?_, ?_⟩
    · have hr : Run B selectRhsEntry σ τ _ := hr₁.seq (Run.ite_true hc hr₂)
      simpa only [selectRhsEntry, selectByKind] using
        hr.mono (K' := 360 * (4 * H ^ 5).size + 750)
          (by simp only [Cond.size, Expr.size]; omega)
    · rw [← hval]
      simpa [spernerQPPaddedKKTRhsByKind, hk0, r] using hout
  · have hc0 := hcondFalse 0 (by omega) hk0
    by_cases hk1 : k = 1
    · obtain ⟨τ, hr₂, hout⟩ :=
        (Lax109476Proofs.RamPadSelector.constantFraction_spec
          B 0 (by omega) (by omega)) υ True.intro
      have hc1 := hcondTrue 1 (by omega) hk1
      refine ⟨τ, ?_, ?_⟩
      · have hr : Run B selectRhsEntry σ τ _ := hr₁.seq (Run.ite_false hc0 (Run.ite_true hc1 hr₂))
        simpa only [selectRhsEntry, selectByKind, zero] using
          hr.mono (K' := 360 * (4 * H ^ 5).size + 750)
            (by simp only [Cond.size, Expr.size]; omega)
      · rw [← hval]
        simpa [spernerQPPaddedKKTRhsByKind, hk0, hk1] using hout
    · have hc1 := hcondFalse 1 (by omega) hk1
      by_cases hk2 : k = 2
      · let j : Fin (q.n + (q.m + q.n)) :=
          ⟨l, hbounds.2.2.1 hk2⟩
        obtain ⟨τ, hr₂, hout⟩ :=
          (SpernerQPPaddedKKTRhsStationarityRAM.selectLowerRhs_spec
            B q.n q.m j (by omega) hnB hmB hlB)
            υ ⟨hI.1.1, hI.1.2.1,
              by simpa only [j] using hlocal⟩
        have hc2 := hcondTrue 2 (by omega) hk2
        refine ⟨τ, ?_, ?_⟩
        · have hr : Run B selectRhsEntry σ τ _ := hr₁.seq
            (Run.ite_false hc0
              (Run.ite_false hc1 (Run.ite_true hc2 hr₂)))
          simpa only [selectRhsEntry, selectByKind] using
            hr.mono (K' := 360 * (4 * H ^ 5).size + 750)
              (by simp only [Cond.size, Expr.size]; omega)
        · rw [← hval]
          simpa [spernerQPPaddedKKTRhsByKind, hk0, hk1, hk2,
            j] using hout
      · have hc2 := hcondFalse 2 (by omega) hk2
        by_cases hk3 : k = 3
        · let j : Fin (q.n + (q.m + q.n)) :=
            ⟨l, hbounds.2.2.2.1 hk3⟩
          obtain ⟨τ, hr₂, hout⟩ :=
            (SpernerQPPaddedKKTRhsStationarityRAM.selectUpperRhs_spec
              B q.n q.m j (by omega) hnB hmB hlB)
              υ ⟨hI.1.1, hI.1.2.1,
                by simpa only [j] using hlocal⟩
          have hc3 := hcondTrue 3 (by omega) hk3
          refine ⟨τ, ?_, ?_⟩
          · have hr : Run B selectRhsEntry σ τ _ := hr₁.seq
              (Run.ite_false hc0
                (Run.ite_false hc1
                  (Run.ite_false hc2 (Run.ite_true hc3 hr₂))))
            simpa only [selectRhsEntry, selectByKind] using
              hr.mono (K' := 360 * (4 * H ^ 5).size + 750)
                (by simp only [Cond.size, Expr.size]; omega)
          · rw [← hval]
            simpa [spernerQPPaddedKKTRhsByKind,
              hk0, hk1, hk2, hk3, j] using hout
        · have hc3 := hcondFalse 3 (by omega) hk3
          by_cases hk4 : k = 4
          · let r : Fin (spernerQPRowCount q.n q.m) :=
              ⟨l, hbounds.2.2.2.2.1 hk4⟩
            obtain ⟨τ, hr₂, hout⟩ :=
              (SpernerQPPaddedKKTRhsTightRAM.selectTightRhs_spec
                B H q r hH hn hρ hw hv hM₀ hRowB
                h7 hWord)
                υ ⟨hI, hend, by simpa only [r] using hlocal⟩
            have hc4 := hcondTrue 4 (by omega) hk4
            refine ⟨τ, ?_, ?_⟩
            · have hr : Run B selectRhsEntry σ τ _ := hr₁.seq
                (Run.ite_false hc0
                  (Run.ite_false hc1
                    (Run.ite_false hc2
                      (Run.ite_false hc3 (Run.ite_true hc4 hr₂)))))
              simpa only [selectRhsEntry, selectByKind] using
                hr.mono (K' := 360 * (4 * H ^ 5).size + 750)
                  (by simp only [Cond.size, Expr.size]; omega)
            · rw [← hval]
              simpa [spernerQPPaddedKKTRhsByKind,
                hk0, hk1, hk2, hk3, hk4, r] using hout
          · have hc4 := hcondFalse 4 (by omega) hk4
            have hk5 : k = 5 := by
              have hle : k ≤ 5 := paddedKind_le_five q.n q.m row.val
              omega
            obtain ⟨τ, hr₂, hout⟩ :=
              (Lax109476Proofs.RamPadSelector.constantFraction_spec
                B 0 (by omega) (by omega)) υ True.intro
            refine ⟨τ, ?_, ?_⟩
            · have hr : Run B selectRhsEntry σ τ _ := hr₁.seq
                (Run.ite_false hc0
                  (Run.ite_false hc1
                    (Run.ite_false hc2
                      (Run.ite_false hc3 (Run.ite_false hc4 hr₂)))))
              simpa only [selectRhsEntry, selectByKind, zero] using
                hr.mono (K' := 360 * (4 * H ^ 5).size + 750)
                  (by simp only [Cond.size, Expr.size]; omega)
            · rw [← hval]
              simpa [spernerQPPaddedKKTRhsByKind,
                hk0, hk1, hk2, hk3, hk4, hk5] using hout

end FairDivision.FE.SpernerQPPaddedKKTRhsEntryRAM
