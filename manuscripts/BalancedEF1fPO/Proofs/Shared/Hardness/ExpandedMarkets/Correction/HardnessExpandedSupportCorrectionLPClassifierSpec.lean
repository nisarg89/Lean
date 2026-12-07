import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedSupportCorrectionLPNumericMeaning
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedSupportCorrectionLPAllowedArray
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxFlatIndexRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryLPVariableDecoder
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Fixed physical correction-LP classifier specification

The correction classifier has one Boolean support-table read in a
local support row.  Its signed rational descriptor is exactly the
typed flat LP datum; all arithmetic and table indices are bounded by
one polynomial machine-width margin.


-/

set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 12000

namespace FairDivision.FE.Hardness
namespace SupportCorrectionLP

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

structure CorrectionClassifierWidth (n B : ℕ) : Prop where
  positive : 0 < n
  bound : (entryCount n + n * n + n + 12) ^ 2 < B

private def HasCode (code : FairDivision.FE.ComparisonLaxNumericCode) (τ : Env) : Prop :=
  τ.vars "fe.entry.kind" = code.kind ∧
    (code.kind = 3 → τ.vars "fe.bank.index" = code.bankIndex ∧
      τ.vars "fe.bank.negative" = code.negative)

private def numericBound (n row : ℕ) : FairDivision.FE.ComparisonLaxNumericCode :=
  if row < n * 4 then
    if row % 4 = 0 ∨ row % 4 = 2 then ⟨1, 0, 0⟩ else ⟨2, 0, 0⟩
  else if row < n * 4 + n * n * 3 then
    let offset := row - n * 4
    if offset % 3 = 0 then ⟨0, 0, 0⟩
    else ⟨3, offset / 3, if offset % 3 = 1 then 0 else 1⟩
  else ⟨3, n * n, 0⟩

private def matrixAfterDecode : Com :=
  match correctionLPMatrixClassifierRAM with
  | .seq _ tail => tail
  | _ => .skip

private theorem matrix_spec (n B row col : ℕ) (allowed : ℕ → Bool)
    (hn : 0 < n) (hr : row < n * 4 + n * n * 3 + 1) (hc : col < n * n + n * n)
    (hwidth : n * 4 + n * n * 3 + (n * n + n * n) + 12 < B) :
    Spec B
      (fun σ => σ.vars "fe.n" = n ∧ σ.vars "fe.n2" = n * n ∧
        σ.vars "fe.row" = row ∧ σ.vars "fe.col" = col ∧
        ∀ cell < n * n, (σ.arrs "fe.allowed")[cell]? = some (if allowed cell then 1 else 0))
      correctionLPMatrixClassifierRAM
      (fun _ τ => HasCode (matrixNumericCode n row col allowed) τ) 310 := by
  have hn_le : n ≤ n * n := Nat.le_mul_of_pos_right _ hn
  have hColGood := Nat.mod_lt col hn
  have hSlackGood := Nat.mod_lt (col - n * n) hn
  have hColAgent : col / n < B := (Nat.div_le_self col n).trans_lt (by omega)
  have hSlackAgent : (col - n * n) / n < B :=
    (Nat.div_le_self _ _).trans_lt ((Nat.sub_le _ _).trans_lt (by omega))
  have hColRange : col < n * n + n * n := by omega
  have hCellRange := (RecoveryLPVariableDecoder.bank_and_cell n col hn hColRange).2.2
  intro σ hσ
  obtain ⟨υ, hPrefix, hSlack, hCell, hAgent, hGood⟩ :=
    RecoveryLPVariableDecoder.program_spec B n col hn hColRange (by omega) (by omega)
      σ ⟨hσ.1, hσ.2.1, hσ.2.2.2.1⟩
  have hnυ : υ.vars "fe.n" = n := (hPrefix.frame_var _ (by decide)).trans hσ.1
  have hn2υ : υ.vars "fe.n2" = n * n := (hPrefix.frame_var _ (by decide)).trans hσ.2.1
  have hRowυ : υ.vars "fe.row" = row := (hPrefix.frame_var _ (by decide)).trans hσ.2.2.1
  have hAllowed (cell : ℕ) (hcell : cell < n * n) :
      (υ.arrs "fe.allowed")[cell]? = some (if allowed cell then 1 else 0) := by
    rw [hPrefix.frame_arr _ (by decide)]
    exact hσ.2.2.2.2 cell hcell
  have hRemainder (a k : ℕ) : a - (a / k) * k = a % k := by
    rw [Nat.mod_eq_sub_mul_div, Nat.mul_comm k]
  have hDiv (a k : ℕ) : a / k ≤ a := Nat.div_le_self _ _
  have hProduct (a k : ℕ) : (a / k) * k ≤ a := Nat.div_mul_le_self _ _
  have hLocalOffset : (row - n * 4) / 3 < B :=
    (Nat.div_le_self _ _).trans_lt ((Nat.sub_le _ _).trans_lt (by omega))
  have hLocalAgent : (row - n * 4) / 3 / n < B :=
    (Nat.div_le_self _ _).trans_lt hLocalOffset
  have hLocalProduct : (row - n * 4) / 3 / n * n < B :=
    (Nat.div_mul_le_self _ _).trans_lt hLocalOffset
  have hLocal : row < n * 4 + n * n * 3 → (row - n * 4) / 3 < n * n := by omega
  have hReadLength (hrange : row < n * 4 + n * n * 3) : (row - n * 4) / 3 <
      (υ.arrs "fe.allowed").length := by
    by_contra! houtside
    have hword := hAllowed _ (hLocal hrange)
    rw [List.getElem?_eq_none houtside] at hword
    contradiction
  have hReadValue (hrange : row < n * 4 + n * n * 3) :
      (υ.arrs "fe.allowed").getD ((row - n * 4) / 3) 0 =
        (if allowed ((row - n * 4) / 3) then 1 else 0) := by
    rw [List.getD_eq_getElem?_getD, hAllowed _ (hLocal hrange), Option.getD_some]
  obtain ⟨τ, hTail, hCode⟩ : ∃ τ, Run B matrixAfterDecode υ τ 290 ∧
      HasCode (matrixNumericCode n row col allowed) τ := by
    clear hPrefix hσ
    by_cases hs : n * n ≤ col
    all_goals
      run_vcg
      all_goals simp only [HasCode, matrixNumericCode, vars_setVar, arrs_setVar,
        String.reduceEq, ite_true, ite_false,
        hnυ, hn2υ, hRowυ, hSlack, hCell, hAgent, hGood, hRemainder,
        RecoveryLPVariableDecoder.cell, ite_eq_left, ite_eq_right, hs,
        Bop.apply_add, Bop.apply_sub, Bop.apply_mul, Bop.apply_div] at *
      all_goals try
        have hWord := hReadValue (by omega)
        have hWordLength := hReadLength (by omega)
      all_goals clear hReadValue hReadLength hAllowed hLocal hRemainder
      all_goals simp_all only [ite_true, ite_false,
        ite_eq_left, ite_eq_right]
      all_goals try simp
      all_goals first | assumption | omega | (split_ifs <;> simp_all <;> omega) | skip
  exact ⟨τ, hPrefix.seq hTail, hCode⟩

private theorem bound_spec (n B row : ℕ) (hr : row < n * 4 + n * n * 3 + 1)
    (hwidth : n * 4 + n * n * 3 + (n * n + n * n) + 12 < B) :
    Spec B
      (fun σ => σ.vars "fe.n" = n ∧ σ.vars "fe.n2" = n * n ∧ σ.vars "fe.row" = row)
      correctionLPBoundClassifierRAM (fun _ τ => HasCode (numericBound n row) τ) 310 := by
  have hRemainder (a k : ℕ) : a - (a / k) * k = a % k := by
    simpa only [Nat.mul_comm] using (Nat.mod_eq_sub_mul_div (x := a) (k := k)).symm
  have hDiv (a k : ℕ) : a / k ≤ a := Nat.div_le_self _ _
  have hProduct (a k : ℕ) : (a / k) * k ≤ a := Nat.div_mul_le_self _ _
  have hOffset : (row - n * 4) / 3 < B :=
    (Nat.div_le_self _ _).trans_lt ((Nat.sub_le _ _).trans_lt (by omega))
  have hAgent : (row - n * 4) / 3 / n < B := (Nat.div_le_self _ _).trans_lt hOffset
  have hAgentProduct : (row - n * 4) / 3 / n * n < B :=
    (Nat.div_mul_le_self _ _).trans_lt hOffset
  intro σ hσ
  run_vcg
  all_goals simp_all only [HasCode, numericBound, vars_setVar, String.reduceEq,
    ite_true, ite_false, ite_eq_left, ite_eq_right, hRemainder, Bop.apply_add, Bop.apply_sub,
    Bop.apply_mul, Bop.apply_div]
  all_goals try simp
  all_goals first | assumption | omega | (split <;> simp_all <;> omega)

/-- Every valid flat cursor is classified by one fixed IMP+ command. -/
theorem correctionLPFlatClassifierRAM_spec
    {n B : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (hWidth : CorrectionClassifierWidth n B)
    (t : Fin (entryCount n)) :
    let code := flatCode allowed t
    Spec B
      (fun σ =>
        σ.arrs "fe.allowed" = allowedWordArray allowed ∧
        σ.vars "build.i" = t.val ∧
        σ.vars "fe.n" = n ∧
        σ.vars "fe.n2" = n * n ∧
        σ.vars "fe.rows" = Fintype.card (Constraint n) ∧
        σ.vars "fe.split" = Fintype.card (Variable n))
      correctionLPFlatClassifierRAM
      (fun _ τ =>
        τ.vars "fe.entry.kind" = code.kind ∧
        (code.kind = 3 →
          τ.vars "fe.bank.index" = code.bankIndex ∧
          τ.vars "fe.bank.negative" = code.negative))
      400 := by
  dsimp only
  have hn := hWidth.positive
  have hn2 : n ≤ n * n := Nat.le_mul_of_pos_right _ hn
  have hrows : Fintype.card (Constraint n) = n * 4 + n * n * 3 + 1 := by
    rw [row_card]
    omega
  have hcols := var_card n
  have hLinear : entryCount n + n * n + n + 12 < B :=
    (Nat.le_self_pow (n := 2) (by decide) _).trans_lt hWidth.bound
  have hCount : t.val < Fintype.card (Constraint n) * Fintype.card (Variable n) +
      Fintype.card (Constraint n) + Fintype.card (Variable n) := t.isLt
  have hsplit : 0 < Fintype.card (Variable n) := by rw [hcols]; omega
  have hindexWidth : Fintype.card (Constraint n) * Fintype.card (Variable n) +
      Fintype.card (Constraint n) + Fintype.card (Variable n) + 3 < B := by
    change entryCount n + 3 < B
    omega
  have hmargin : n * 4 + n * n * 3 + (n * n + n * n) + 12 < B := by
    have h : Fintype.card (Constraint n) + Fintype.card (Variable n) ≤ entryCount n := by
      change Fintype.card (Constraint n) + Fintype.card (Variable n) ≤
        Fintype.card (Constraint n) * Fintype.card (Variable n) +
          Fintype.card (Constraint n) + Fintype.card (Variable n)
      omega
    rw [hrows, hcols] at h
    omega
  have hindex := FairDivision.FE.comparisonLaxFlatIndexRAM_linear_spec
    B (Fintype.card (Constraint n)) (Fintype.card (Variable n)) t.val
    (by omega) hsplit hindexWidth hCount
  have hnumeric := flatNumericCode_value hn allowed t
  intro σ hσ
  obtain ⟨υ, hIndexRun, hSegment, hMatrixIndex, hBoundIndex, _⟩ :=
    hindex σ ⟨hσ.2.1, hσ.2.2.2.2.1, hσ.2.2.2.2.2⟩
  have hnυ : υ.vars "fe.n" = n := (hIndexRun.frame_var _ (by decide)).trans hσ.2.2.1
  have hn2υ : υ.vars "fe.n2" = n * n := (hIndexRun.frame_var _ (by decide)).trans hσ.2.2.2.1
  have hAllowedυ : υ.arrs "fe.allowed" = allowedWordArray allowed :=
    (hIndexRun.frame_arr _ (by decide)).trans hσ.1
  have hLookup (cell : ℕ) (hc : cell < n * n) : (υ.arrs "fe.allowed")[cell]? =
      some (if allowedNumeric allowed cell then 1 else 0) := by
    rw [hAllowedυ]
    exact allowedNumeric_word hn allowed cell hc
  have segment_test {segment : ℕ} (h : υ.vars "fe.segment" = segment) (j : ℕ)
      (hs : segment < B) (hj : j < B) :
      (Cond.eq (.var "fe.segment") (.lit j)).evalB B υ = some (segment == j) := by
    simpa only [h] using evalB_condEq
      (evalB_var (B := B) (σ := υ) (x := "fe.segment") (h ▸ hs)) (evalB_lit hj)
  let tail : Com :=
    .ite (.eq (.var "fe.segment") (.lit 0)) correctionLPMatrixClassifierRAM
      (.ite (.eq (.var "fe.segment") (.lit 1)) correctionLPBoundClassifierRAM
        (.assign "fe.entry.kind" (.lit 0)))
  have compose (τ : Env) (h : Run B tail υ τ 330) (hc : HasCode (flatCode allowed t) τ) :
      ∃ τ, Run B correctionLPFlatClassifierRAM σ τ 400 ∧ HasCode (flatCode allowed t) τ :=
    ⟨τ, by
      change Run B (.seq FairDivision.FE.comparisonLaxFlatIndexRAM tail) σ τ _
      exact hIndexRun.seq h, hc⟩
  rcases FairDivision.FE.comparisonLaxFlatPosition_ranges
      (Fintype.card (Constraint n)) (Fintype.card (Variable n)) t.val hsplit hCount with
    hmat | hrest
  · obtain ⟨hRow, hCol⟩ := hMatrixIndex hmat.1
    have hseg : υ.vars "fe.segment" = 0 := by
      simpa only [FairDivision.FE.comparisonLaxFlatSegment, ite_eq_left hmat.1] using hSegment
    have hTest : (Cond.eq (.var "fe.segment") (.lit 0)).evalB B υ = some true := by
      simpa using segment_test hseg 0 (by omega) (by omega)
    obtain ⟨τ, hRun, hCode⟩ := matrix_spec n B _ _ (allowedNumeric allowed) hn
      (by simpa only [hrows] using hmat.2.1) (by simpa only [hcols] using hmat.2.2)
      hmargin υ ⟨hnυ, hn2υ, hRow, hCol, hLookup⟩
    have hmatN : t.val < (n * 4 + n * n * 3 + 1) * (n * n + n * n) := by
      simpa only [hrows, hcols] using hmat.1
    have heq : flatCode allowed t = matrixNumericCode n
        (t.val / Fintype.card (Variable n)) (t.val % Fintype.card (Variable n))
        (allowedNumeric allowed) := by
      rw [← hnumeric]
      simp only [flatNumericCode, ite_eq_left hmatN, hcols]
    exact compose τ ((Run.ite_true hTest hRun).mono (by decide)) (heq.symm ▸ hCode)
  · rcases hrest with hb | ho
    · have hnotmat := Nat.not_lt_of_ge hb.1
      have hRow := hBoundIndex ⟨hb.1, hb.2.1⟩
      have hseg : υ.vars "fe.segment" = 1 := by
        simpa only [FairDivision.FE.comparisonLaxFlatSegment, ite_eq_right hnotmat,
          ite_eq_left hb.2.1] using hSegment
      have hTest0 : (Cond.eq (.var "fe.segment") (.lit 0)).evalB B υ = some false := by
        simpa using segment_test hseg 0 (by omega) (by omega)
      have hTest1 : (Cond.eq (.var "fe.segment") (.lit 1)).evalB B υ = some true := by
        simpa using segment_test hseg 1 (by omega) (by omega)
      obtain ⟨τ, hRun, hCode⟩ := bound_spec n B _
        (by simpa only [hrows] using hb.2.2) hmargin υ ⟨hnυ, hn2υ, hRow⟩
      let r : Fin (Fintype.card (Constraint n)) := ⟨_, hb.2.2⟩
      have heq : flatCode allowed t = numericBound n r.val := by
        unfold flatCode
        dsimp only
        simp only [dite_eq_right hnotmat, dite_eq_left hb.2.1]
        exact (boundNumericCode_value hn r).symm
      exact compose τ ((Run.ite_false hTest0 (Run.ite_true hTest1 hRun)).mono (by decide))
        (heq.symm ▸ hCode)
    · have hnotmat : ¬ t.val < Fintype.card (Constraint n) * Fintype.card (Variable n) := by omega
      have hnotrhs := Nat.not_lt_of_ge ho.1
      have hseg : υ.vars "fe.segment" = 2 := by
        simpa only [FairDivision.FE.comparisonLaxFlatSegment, ite_eq_right hnotmat,
          ite_eq_right hnotrhs] using hSegment
      have hTest0 : (Cond.eq (.var "fe.segment") (.lit 0)).evalB B υ = some false := by
        simpa using segment_test hseg 0 (by omega) (by omega)
      have hTest1 : (Cond.eq (.var "fe.segment") (.lit 1)).evalB B υ = some false := by
        simpa using segment_test hseg 1 (by omega) (by omega)
      let τ := υ.setVar "fe.entry.kind" 0
      have hZero : Run B (.assign "fe.entry.kind" (.lit 0)) υ τ 2 :=
        Run.assign (evalB_lit (by omega))
      have hCode : HasCode (flatCode allowed t) τ := by
        have hFlat : flatCode allowed t = ⟨0, 0, 0⟩ := by
          simp only [flatCode, dite_eq_right hnotmat, dite_eq_right hnotrhs, objectiveCode]
        simp [HasCode, τ, hFlat]
      exact compose τ ((Run.ite_false hTest0 (Run.ite_false hTest1 hZero)).mono (by decide)) hCode

end SupportCorrectionLP
end FairDivision.FE.Hardness
