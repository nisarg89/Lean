import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLPNumericMeaning
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxFlatIndexRAM
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Physical common-gain LP classifier specification

The command uses a fixed branch tree after the shared flat-position
decoder.  For every finite slot it sets the four-way descriptor of
that exact rational program datum.  One polynomial machine-width
margin covers all quotient, product, and bank-index intermediates.


-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FairDivision.FE.Hardness
namespace RationalCommonLP

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- A single elementary width margin for the classifier. -/
structure CommonClassifierWidth (A B : ℕ) : Prop where
  positive : 0 < A
  bound : (entryCount A + A * A + A + 12) ^ 2 < B

/-- The fixed common-LP command sets exactly the typed four-way code. -/
theorem commonLPFlatClassifierRAM_spec
    (A B : ℕ) (hWidth : CommonClassifierWidth A B)
    (t : Fin (entryCount A)) :
    let code := flatCode A t
    Spec B
      (fun σ =>
        σ.vars "build.i" = t.val ∧
        σ.vars "fe.a" = A ∧
        σ.vars "fe.a2" = A * A ∧
        σ.vars "fe.twoa" = 2 * A ∧
        σ.vars "fe.rows" =
          Fintype.card (CommonLPRow A) ∧
        σ.vars "fe.split" =
          Fintype.card (CommonLPVar A))
      commonLPFlatClassifierRAM
      (fun _ τ =>
        τ.vars "fe.entry.kind" = code.kind ∧
        (code.kind = 3 →
          τ.vars "fe.bank.index" = code.bankIndex ∧
          τ.vars "fe.bank.negative" = code.negative))
      300 := by
  dsimp only
  have hA := hWidth.positive
  have hWidthBound := hWidth.bound
  have hLinear : entryCount A + A * A + A + 12 < B :=
    (Nat.le_self_pow (n := 2) (by decide : (2 : ℕ) ≠ 0)
      (entryCount A + A * A + A + 12)).trans_lt hWidthBound
  have hrows := row_card A
  have hcols := var_card A
  have hCountNumeric : entryCount A =
      3 * A * (A * A + 2) + 3 * A + (A * A + 2) := by
    simp only [entryCount, hrows, hcols]
  have hB : 3 < B := by omega
  have hAB : A < B := by omega
  have hA2B : A * A < B := by omega
  have hTwoAB : 2 * A < B := by omega
  have hA2OneB : A * A + 1 < B := by omega
  let HasCode (code : FairDivision.FE.ComparisonLaxNumericCode) (τ : Env) : Prop :=
    τ.vars "fe.entry.kind" = code.kind ∧
      (code.kind = 3 → τ.vars "fe.bank.index" = code.bankIndex ∧
        τ.vars "fe.bank.negative" = code.negative)
  have hMatrix (row col : ℕ) (hr : row < 3 * A) (hc : col < A * A + 2) :
      Spec B
        (fun δ => δ.vars "fe.a" = A ∧ δ.vars "fe.a2" = A * A ∧
          δ.vars "fe.twoa" = 2 * A ∧ δ.vars "fe.row" = row ∧
          δ.vars "fe.col" = col)
        commonLPMatrixClassifierRAM
        (fun _ τ => HasCode (matrixNumericCode A row col) τ) 220 := by
    have hrowB : row < B := by omega
    have hcolB : col < B := by omega
    have hquot := Nat.div_le_self col A
    have hprod := Nat.div_mul_le_self col A
    have hquotB : col / A < B := hquot.trans_lt hcolB
    have hprodB : (col / A) * A < B := hprod.trans_lt hcolB
    have hremB : col - (col / A) * A < B :=
      (Nat.sub_le _ _).trans_lt hcolB
    have hsum : (col / A) * A + (col - (col / A) * A) = col := by omega
    have hsumB : (col / A) * A + (col - (col / A) * A) < B := by omega
    have hRemainder : col - (col / A) * A = col % A := by
      simpa only [Nat.mul_comm] using
        (Nat.mod_eq_sub_mul_div (x := col) (k := A)).symm
    have hrowSubAB : row - A < B := (Nat.sub_le _ _).trans_lt hrowB
    have hrowSubTwoAB : row - 2 * A < B := (Nat.sub_le _ _).trans_lt hrowB
    run_vcg
    all_goals simp_all only [HasCode, matrixNumericCode, vars_setVar, String.reduceEq,
      ite_true, ite_false, ite_eq_left, ite_eq_right, hRemainder,
      Bop.apply_add, Bop.apply_sub, Bop.apply_mul, Bop.apply_div]
    all_goals try simp
    all_goals first | assumption | omega | (split <;> simp_all <;> omega)
  have hBound (row : ℕ) (hr : row < 3 * A) :
      Spec B
        (fun δ => δ.vars "fe.a2" = A * A ∧ δ.vars "fe.twoa" = 2 * A ∧
          δ.vars "fe.row" = row)
        commonLPBoundClassifierRAM
        (fun _ τ => HasCode
          (if row < 2 * A then (⟨1, 0, 0⟩ : FairDivision.FE.ComparisonLaxNumericCode)
           else ⟨3, A * A + (row - 2 * A), 1⟩) τ) 220 := by
    have hrowB : row < B := by omega
    have hoff : row - 2 * A < A := by omega
    have hoffB : row - 2 * A < B := by omega
    have hbankB : A * A + (row - 2 * A) < B := by omega
    run_vcg
    all_goals simp_all only [HasCode, vars_setVar, String.reduceEq, ite_true, ite_false,
      ite_eq_left, ite_eq_right, Bop.apply_add, Bop.apply_sub, Bop.apply_mul]
    all_goals try simp
    all_goals first | assumption | omega | (split <;> simp_all <;> omega)
  have hObjective (col : ℕ) (hc : col < A * A + 2) :
      Spec B
        (fun δ => δ.vars "fe.a2" = A * A ∧ δ.vars "fe.col" = col)
        commonLPObjectiveClassifierRAM
        (fun _ τ => HasCode
          (if col < A * A then (⟨0, 0, 0⟩ : FairDivision.FE.ComparisonLaxNumericCode)
           else if col = A * A + 1 then ⟨1, 0, 0⟩ else ⟨2, 0, 0⟩) τ) 220 := by
    have hcolB : col < B := by omega
    run_vcg
    all_goals simp_all only [HasCode, vars_setVar, String.reduceEq, ite_true, ite_false,
      ite_eq_left, ite_eq_right, Bop.apply_add]
    all_goals try simp
    all_goals first | assumption | omega | (split <;> simp_all <;> omega)
  have hSegmentEq (δ : Env) (segment target : ℕ)
      (hδ : δ.vars "fe.segment" = segment)
      (hsB : segment < B) (htB : target < B) :
      (Cond.eq (.var "fe.segment") (.lit target)).evalB B δ =
        some (segment == target) := by
    simpa only [hδ] using
      (evalB_condEq
        (evalB_var (B := B) (σ := δ) (x := "fe.segment")
          (by simpa only [hδ] using hsB))
        (evalB_lit htB))
  have hCount : t.val <
      Fintype.card (CommonLPRow A) * Fintype.card (CommonLPVar A) +
        Fintype.card (CommonLPRow A) + Fintype.card (CommonLPVar A) := by
    simpa only [entryCount] using t.isLt
  have hsplit : 0 < Fintype.card (CommonLPVar A) := by rw [hcols]; omega
  have hIndexWidth :
      Fintype.card (CommonLPRow A) * Fintype.card (CommonLPVar A) +
        Fintype.card (CommonLPRow A) + Fintype.card (CommonLPVar A) + 3 < B := by
    change entryCount A + 3 < B
    omega
  have hindex := FairDivision.FE.comparisonLaxFlatIndexRAM_linear_spec
    B (Fintype.card (CommonLPRow A)) (Fintype.card (CommonLPVar A))
    t.val hB hsplit hIndexWidth hCount
  have hnumeric := flatNumericCode_value hA t
  let tail : Com :=
    .ite (.eq (.var "fe.segment") (.lit 0)) commonLPMatrixClassifierRAM
      (.ite (.eq (.var "fe.segment") (.lit 1))
        commonLPBoundClassifierRAM commonLPObjectiveClassifierRAM)
  intro σ hσ
  obtain ⟨υ, hrunIndex, hsegment, hmatrix, hrhs, hcost⟩ :=
    hindex σ ⟨hσ.1, hσ.2.2.2.2.1, hσ.2.2.2.2.2⟩
  have hAυ : υ.vars "fe.a" = A :=
    (hrunIndex.frame_var _ (by decide)).trans hσ.2.1
  have hA2υ : υ.vars "fe.a2" = A * A :=
    (hrunIndex.frame_var _ (by decide)).trans hσ.2.2.1
  have hTwoAυ : υ.vars "fe.twoa" = 2 * A :=
    (hrunIndex.frame_var _ (by decide)).trans hσ.2.2.2.1
  rcases FairDivision.FE.comparisonLaxFlatPosition_ranges
      (Fintype.card (CommonLPRow A)) (Fintype.card (CommonLPVar A))
      t.val hsplit hCount with hmat | hrest
  · have hmatN : t.val < 3 * A * (A * A + 2) := by
      simpa only [hrows, hcols] using hmat.1
    have hcode : flatCode A t = matrixNumericCode A
        (t.val / Fintype.card (CommonLPVar A))
        (t.val % Fintype.card (CommonLPVar A)) := by
      rw [← hnumeric]
      simp only [flatNumericCode, ite_eq_left hmatN, hcols]
    have hseg : υ.vars "fe.segment" = 0 := by
      simpa only [FairDivision.FE.comparisonLaxFlatSegment, ite_eq_left hmat.1] using hsegment
    obtain ⟨hrowυ, hcolυ⟩ := hmatrix hmat.1
    obtain ⟨τ, hrunMatrix, hpost⟩ := hMatrix
      (t.val / Fintype.card (CommonLPVar A))
      (t.val % Fintype.card (CommonLPVar A))
      (by simpa only [hrows] using hmat.2.1)
      (by simpa only [hcols] using hmat.2.2)
      υ ⟨hAυ, hA2υ, hTwoAυ, hrowυ, hcolυ⟩
    have htest : (Cond.eq (.var "fe.segment") (.lit 0)).evalB B υ = some true := by
      simpa using hSegmentEq υ 0 0 hseg (by omega) (by omega)
    have hrunTail : Run B tail υ τ 230 := by
      dsimp only [tail]
      exact (Run.ite_true htest hrunMatrix).mono (by decide)
    refine ⟨τ, ?_, ?_⟩
    · simpa only [commonLPFlatClassifierRAM, tail] using hrunIndex.seq hrunTail
    · simpa only [HasCode, hcode] using hpost
  · rcases hrest with hrhsRange | hobjRange
    · have hnotmat : ¬t.val <
          Fintype.card (CommonLPRow A) * Fintype.card (CommonLPVar A) := by omega
      have hnotmatN : ¬t.val < 3 * A * (A * A + 2) := by
        simpa only [hrows, hcols] using hnotmat
      have hrhsN : t.val < 3 * A * (A * A + 2) + 3 * A := by
        simpa only [hrows, hcols] using hrhsRange.2.1
      have hcode : flatCode A t =
          (if t.val - Fintype.card (CommonLPRow A) *
                Fintype.card (CommonLPVar A) < 2 * A then
            (⟨1, 0, 0⟩ : FairDivision.FE.ComparisonLaxNumericCode)
           else ⟨3, A * A + (t.val - Fintype.card (CommonLPRow A) *
             Fintype.card (CommonLPVar A) - 2 * A), 1⟩) := by
        rw [← hnumeric]
        simp only [flatNumericCode, ite_eq_right hnotmatN, ite_eq_left hrhsN, hrows, hcols]
      have hseg : υ.vars "fe.segment" = 1 := by
        simpa only [FairDivision.FE.comparisonLaxFlatSegment,
          ite_eq_right hnotmat, ite_eq_left hrhsRange.2.1] using hsegment
      have hrowυ := hrhs ⟨hrhsRange.1, hrhsRange.2.1⟩
      obtain ⟨τ, hrunBound, hpost⟩ := hBound
        (t.val - Fintype.card (CommonLPRow A) * Fintype.card (CommonLPVar A))
        (by simpa only [hrows] using hrhsRange.2.2)
        υ ⟨hA2υ, hTwoAυ, hrowυ⟩
      have htest0 : (Cond.eq (.var "fe.segment") (.lit 0)).evalB B υ = some false := by
        simpa using hSegmentEq υ 1 0 hseg (by omega) (by omega)
      have htest1 : (Cond.eq (.var "fe.segment") (.lit 1)).evalB B υ = some true := by
        simpa using hSegmentEq υ 1 1 hseg (by omega) (by omega)
      have hinner : Run B
          (.ite (.eq (.var "fe.segment") (.lit 1))
            commonLPBoundClassifierRAM commonLPObjectiveClassifierRAM) υ τ 224 :=
        Run.ite_true htest1 hrunBound
      have hrunTail : Run B tail υ τ 230 := by
        dsimp only [tail]
        exact (Run.ite_false htest0 hinner).mono (by decide)
      refine ⟨τ, ?_, ?_⟩
      · simpa only [commonLPFlatClassifierRAM, tail] using hrunIndex.seq hrunTail
      · simpa only [HasCode, hcode] using hpost
    · have hnotmat : ¬t.val <
          Fintype.card (CommonLPRow A) * Fintype.card (CommonLPVar A) := by omega
      have hnotrhs : ¬t.val <
          Fintype.card (CommonLPRow A) * Fintype.card (CommonLPVar A) +
            Fintype.card (CommonLPRow A) := by omega
      have hnotmatN : ¬t.val < 3 * A * (A * A + 2) := by
        simpa only [hrows, hcols] using hnotmat
      have hnotrhsN : ¬t.val < 3 * A * (A * A + 2) + 3 * A := by
        simpa only [hrows, hcols] using hnotrhs
      have hcode : flatCode A t =
          (let col := t.val - (Fintype.card (CommonLPRow A) *
              Fintype.card (CommonLPVar A) + Fintype.card (CommonLPRow A))
           if col < A * A then (⟨0, 0, 0⟩ : FairDivision.FE.ComparisonLaxNumericCode)
           else if col = A * A + 1 then ⟨1, 0, 0⟩ else ⟨2, 0, 0⟩) := by
        rw [← hnumeric]
        simp only [flatNumericCode, ite_eq_right hnotmatN, ite_eq_right hnotrhsN, hrows, hcols]
      have hseg : υ.vars "fe.segment" = 2 := by
        simpa only [FairDivision.FE.comparisonLaxFlatSegment,
          ite_eq_right hnotmat, ite_eq_right hnotrhs] using hsegment
      have hcolυ := hcost hobjRange.1
      obtain ⟨τ, hrunObjective, hpost⟩ := hObjective
        (t.val - (Fintype.card (CommonLPRow A) * Fintype.card (CommonLPVar A) +
          Fintype.card (CommonLPRow A)))
        (by simpa only [hcols] using hobjRange.2) υ ⟨hA2υ, hcolυ⟩
      have htest0 : (Cond.eq (.var "fe.segment") (.lit 0)).evalB B υ = some false := by
        simpa using hSegmentEq υ 2 0 hseg (by omega) (by omega)
      have htest1 : (Cond.eq (.var "fe.segment") (.lit 1)).evalB B υ = some false := by
        simpa using hSegmentEq υ 2 1 hseg (by omega) (by omega)
      have hinner : Run B
          (.ite (.eq (.var "fe.segment") (.lit 1))
            commonLPBoundClassifierRAM commonLPObjectiveClassifierRAM) υ τ 224 :=
        Run.ite_false htest1 hrunObjective
      have hrunTail : Run B tail υ τ 230 := by
        dsimp only [tail]
        exact (Run.ite_false htest0 hinner).mono (by decide)
      refine ⟨τ, ?_, ?_⟩
      · simpa only [commonLPFlatClassifierRAM, tail] using hrunIndex.seq hrunTail
      · simpa only [HasCode, hcode] using hpost

end RationalCommonLP
end FairDivision.FE.Hardness
